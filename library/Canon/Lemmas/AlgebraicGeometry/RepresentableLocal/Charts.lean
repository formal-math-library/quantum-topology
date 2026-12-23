/-
A sheaf on schemes over a base covered by open charts is representable.
-/
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.Total
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# Representability by open charts

Let `F` be a Zariski sheaf on schemes over `T` and `u i ∈ F(W i)` a family of charts. If each
chart is a monomorphism, being in a given chart is an open condition tested on field-valued
points, and every field-valued point is, after extension, in some chart, then `F` is represented
by a scheme covered by the `W i` as open subschemes. All conditions are tested on affine schemes.
The values of `F` need not be small; smallness follows from the charts.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.RepresentableLocal

variable {T : Scheme.{u}} {F : (Over T)ᵒᵖ ⥤ Type w}

/-- Sections of a sheaf over a scheme over `T` that agree on an open cover agree. -/
theorem eq_of_openCover (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F) {X : Over T}
    (𝒰 : Scheme.OpenCover.{u} X.left) {s t : F.obj (op X)}
    (h : ∀ j, F.map (Over.homMk (U := Over.mk (𝒰.f j ≫ X.hom)) (𝒰.f j) rfl).op s =
      F.map (Over.homMk (U := Over.mk (𝒰.f j ≫ X.hom)) (𝒰.f j) rfl).op t) : s = t := by
  refine (hF _ (GrothendieckTopology.overEquiv_symm_mem_over _ X _
    (Scheme.Cover.mem_grothendieckTopology 𝒰))).isSeparatedFor.ext fun Z f hf ↦ ?_
  obtain ⟨V, a, b, ⟨j⟩, hab⟩ := hf
  have ha : a ≫ 𝒰.f j ≫ X.hom = Z.hom := by
    rw [← Category.assoc, hab]; exact Over.w f
  let a' : Z ⟶ Over.mk (𝒰.f j ≫ X.hom) := Over.homMk a ha
  have hf' : f = a' ≫ Over.homMk (U := Over.mk (𝒰.f j ≫ X.hom)) (𝒰.f j) rfl :=
    Over.OverMorphism.ext hab.symm
  rw [hf', op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg (F.map a'.op) (h j)

/-- A section injective on affine test schemes is injective on all test schemes. -/
theorem injective_of_affine {W : Over T} {w : F.obj (op W)}
    (h : ∀ Y : Over T, IsAffine Y.left → ∀ a b : Y ⟶ W,
      F.map a.op w = F.map b.op w → a = b)
    {Y : Over T} (a b : Y ⟶ W) (e : F.map a.op w = F.map b.op w) : a = b := by
  refine Over.OverMorphism.ext (Scheme.Cover.hom_ext Y.left.affineCover _ _ fun i ↦ ?_)
  let κ : Over.mk (Y.left.affineCover.f i ≫ Y.hom) ⟶ Y := Over.homMk (Y.left.affineCover.f i) rfl
  have := h _ (inferInstanceAs (IsAffine (Y.left.affineCover.X i))) (κ ≫ a) (κ ≫ b)
    (by simpa [Functor.map_comp_apply] using congrArg (F.map κ.op) e)
  exact congrArg (fun φ ↦ φ.left) this

/-- The points of `Y` at which a section is in a chart form an open subscheme, on which it is in
the chart, and through which every map pulling the section back into the chart factors. -/
theorem exists_chart_locus (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F)
    {W : Over T} {w : F.obj (op W)}
    (hmono : ∀ Y : Over T, IsAffine Y.left → ∀ a b : Y ⟶ W,
      F.map a.op w = F.map b.op w → a = b)
    (hopen : ∀ Y : Over T, IsAffine Y.left → ∀ (s : F.obj (op Y)) (K : Type u) [Field K]
      (τ : Spec (.of K) ⟶ Y.left),
      (∃ a : Over.mk (τ ≫ Y.hom) ⟶ W,
        F.map a.op w = F.map (Over.homMk (U := Over.mk (τ ≫ Y.hom)) τ rfl).op s) →
      ∃ V : Y.left.Opens, Set.range τ ⊆ V ∧ ∃ a : Over.mk (V.ι ≫ Y.hom) ⟶ W,
        F.map a.op w = F.map (Over.homMk (U := Over.mk (V.ι ≫ Y.hom)) V.ι rfl).op s)
    (Y : Over T) (s : F.obj (op Y)) :
    ∃ U : Y.left.Opens,
      (∃ a : Over.mk (U.ι ≫ Y.hom) ⟶ W,
        F.map a.op w = F.map (Over.homMk (U := Over.mk (U.ι ≫ Y.hom)) U.ι rfl).op s) ∧
      ∀ (Z : Over T) (g : Z ⟶ Y),
        (∃ a : Z ⟶ W, F.map a.op w = F.map g.op s) → Set.range g.left ⊆ U := by
  let P : Y.left.Opens → Prop := fun V ↦ ∃ a : Over.mk (V.ι ≫ Y.hom) ⟶ W,
    F.map a.op w = F.map (Over.homMk (U := Over.mk (V.ι ≫ Y.hom)) V.ι rfl).op s
  let V : {V : Y.left.Opens // P V} → Y.left.Opens := Subtype.val
  refine ⟨⨆ k, V k, ?_, fun Z g ⟨a, ha⟩ ↦ ?_⟩
  · let 𝒰 := Scheme.Opens.iSupOpenCover V
    have hf (k) : 𝒰.f k ≫ (⨆ k, V k).ι = (V k).ι := Scheme.homOfLE_ι _ (le_iSup V k)
    choose a ha using fun k : {V : Y.left.Opens // P V} ↦ k.2
    have hover (k l : {V : Y.left.Opens // P V}) : pullback.fst (𝒰.f k) (𝒰.f l) ≫ (a k).left =
        pullback.snd (𝒰.f k) (𝒰.f l) ≫ (a l).left := by
      have hcond : pullback.fst (𝒰.f k) (𝒰.f l) ≫ (V k).ι =
          pullback.snd (𝒰.f k) (𝒰.f l) ≫ (V l).ι :=
        ((congrArg (pullback.fst (𝒰.f k) (𝒰.f l) ≫ ·) (hf k)).symm.trans
          (pullback.condition_assoc _)).trans (congrArg (pullback.snd (𝒰.f k) (𝒰.f l) ≫ ·) (hf l))
      let Z : Over T := Over.mk (pullback.fst (𝒰.f k) (𝒰.f l) ≫ (V k).ι ≫ Y.hom)
      let p : Z ⟶ Over.mk ((V k).ι ≫ Y.hom) := Over.homMk (pullback.fst _ _) rfl
      let q : Z ⟶ Over.mk ((V l).ι ≫ Y.hom) :=
        Over.homMk (pullback.snd _ _) ((reassoc_of% hcond) Y.hom).symm
      let c : Z ⟶ Y := Over.homMk (pullback.fst (𝒰.f k) (𝒰.f l) ≫ (V k).ι) (Category.assoc _ _ _)
      refine congrArg (fun φ ↦ φ.left) (injective_of_affine hmono (p ≫ a k) (q ≫ a l) ?_)
      refine ((map_map_eq F p (a k) _ rfl w).symm.trans ?_).trans (map_map_eq F q (a l) _ rfl w)
      exact ((congrArg (F.map p.op) (ha k)).trans (map_map_eq F p _ c rfl s)).trans
        ((congrArg (F.map q.op) (ha l)).trans (map_map_eq F q
          (Over.homMk (U := Over.mk ((V l).ι ≫ Y.hom)) (V l).ι rfl) c hcond.symm s)).symm
    let φ := Scheme.Cover.glueMorphisms 𝒰 (fun k ↦ (a k).left) hover
    have hφ (k) : 𝒰.f k ≫ φ = (a k).left := Scheme.Cover.ι_glueMorphisms 𝒰 _ hover k
    refine ⟨Over.homMk φ (Scheme.Cover.hom_ext 𝒰 _ _ fun k ↦ ?_), ?_⟩
    · rw [reassoc_of% hφ k]
      exact (Over.w (a k)).trans ((reassoc_of% (hf k)) _).symm
    · refine eq_of_openCover hF 𝒰 fun k ↦ ?_
      let e : Over.mk (𝒰.f k ≫ (⨆ k, V k).ι ≫ Y.hom) ⟶ Over.mk ((V k).ι ≫ Y.hom) :=
        Over.homMk (𝟙 _) ((Category.id_comp _).trans ((reassoc_of% (hf k)) _).symm)
      refine (map_map_eq F _ _ (e ≫ a k) ?_ w).trans (Eq.trans ?_
        (map_map_eq F _ _ (e ≫ Over.homMk (U := Over.mk ((V k).ι ≫ Y.hom)) (V k).ι rfl) ?_ s).symm)
      · exact (hφ k).trans (Category.id_comp _).symm
      · exact ((map_map_eq F e _ _ rfl w).symm.trans (congrArg (F.map e.op) (ha k))).trans
          (map_map_eq F e _ _ rfl s)
      · exact (hf k).trans (Category.id_comp _).symm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨Y₀, hY₀, hz, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
      (TopologicalSpace.Opens.mem_top (g.left z))
    let K := Z.left.residueField z
    let q := Z.left.fromSpecResidueField z ≫ g.left
    have hq : Set.range q ⊆ Set.range Y₀.ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      exact hz
    let τ : Spec K ⟶ Y₀ := IsOpenImmersion.lift Y₀.ι q hq
    have hτ : τ ≫ Y₀.ι = q := IsOpenImmersion.lift_fac _ _ _
    let j : Over.mk (Y₀.ι ≫ Y.hom) ⟶ Y := Over.homMk Y₀.ι rfl
    let e : Over.mk (τ ≫ Y₀.ι ≫ Y.hom) ⟶ Z := Over.homMk (Z.left.fromSpecResidueField z) (by
      change Z.left.fromSpecResidueField z ≫ Z.hom = τ ≫ Y₀.ι ≫ Y.hom
      rw [reassoc_of% hτ]
      simp [q])
    obtain ⟨V₀, hV₀, b, hb⟩ := hopen (Over.mk (Y₀.ι ≫ Y.hom)) hY₀ (F.map j.op s) K τ ⟨e ≫ a, by
      rw [op_comp, Functor.map_comp_apply, ha]
      exact ((map_map_eq F _ _ (e ≫ g) rfl s).trans (map_map_eq F _ j _ hτ s).symm)⟩
    let V₁ := (V₀.ι ≫ Y₀.ι).opensRange
    let h : (V₁ : Scheme) ⟶ V₀ := IsOpenImmersion.lift (V₀.ι ≫ Y₀.ι) V₁.ι (by
      rw [Scheme.Opens.range_ι]; exact subset_rfl)
    have hh : h ≫ V₀.ι ≫ Y₀.ι = V₁.ι := IsOpenImmersion.lift_fac _ _ _
    let h' : Over.mk (V₁.ι ≫ Y.hom) ⟶ Over.mk (V₀.ι ≫ Y₀.ι ≫ Y.hom) :=
      Over.homMk h (by
        change h ≫ V₀.ι ≫ Y₀.ι ≫ Y.hom = V₁.ι ≫ Y.hom
        rw [← hh]; simp)
    have hP : P V₁ := ⟨h' ≫ b, by
      rw [op_comp, Functor.map_comp_apply, hb]
      exact (congrArg _ (map_map_eq F _ j (Over.homMk (U := Over.mk (V₀.ι ≫ Y₀.ι ≫ Y.hom))
        (V₀.ι ≫ Y₀.ι) (Category.assoc _ _ _)) rfl s)).trans (map_map_eq F _ _ _ hh s)⟩
    refine le_iSup V ⟨V₁, hP⟩ ?_
    have hp : τ (IsLocalRing.closedPoint K) ∈ V₀ := hV₀ ⟨_, rfl⟩
    refine ⟨⟨_, hp⟩, ?_⟩
    change (τ ≫ Y₀.ι) (IsLocalRing.closedPoint K) = g.left z
    rw [hτ]
    exact congrArg g.left (Scheme.fromSpecResidueField_apply _ _)

/-- A Zariski sheaf with a covering family of open charts has small values: a section is
determined by its loci in the charts and the maps to the charts there. -/
theorem small_of_charts
    (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F) {ι : Type u} (W : ι → Over T)
    (u : ∀ i, F.obj (op (W i)))
    (hmono : ∀ i (Y : Over T), IsAffine Y.left → ∀ a b : Y ⟶ W i,
      F.map a.op (u i) = F.map b.op (u i) → a = b)
    (hopen : ∀ i (Y : Over T), IsAffine Y.left → ∀ (s : F.obj (op Y)) (K : Type u) [Field K]
      (τ : Spec (.of K) ⟶ Y.left),
      (∃ a : Over.mk (τ ≫ Y.hom) ⟶ W i,
        F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (τ ≫ Y.hom)) τ rfl).op s) →
      ∃ V : Y.left.Opens, Set.range τ ⊆ V ∧ ∃ a : Over.mk (V.ι ≫ Y.hom) ⟶ W i,
        F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (V.ι ≫ Y.hom)) V.ι rfl).op s)
    (hcover : ∀ Y : Over T, IsAffine Y.left → ∀ (s : F.obj (op Y)) (y : Y.left),
      ∃ (i : ι) (K : Type u) (_ : Field K) (τ : Spec (.of K) ⟶ Y.left), y ∈ Set.range τ ∧
        ∃ a : Over.mk (τ ≫ Y.hom) ⟶ W i,
          F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (τ ≫ Y.hom)) τ rfl).op s)
    (Y : Over T) :
    Small.{u} (F.obj (op Y)) := by
  choose U hUa hU using fun (s : F.obj (op Y)) i ↦
    exists_chart_locus hF (hmono i) (hopen i) Y s
  choose a ha using hUa
  refine small_of_injective (β := Σ U : ι → Y.left.Opens,
    ∀ i, Over.mk ((U i).ι ≫ Y.hom) ⟶ W i) (f := fun s ↦ ⟨U s, a s⟩) fun s t h ↦ ?_
  have hUtop : TopologicalSpace.IsOpenCover (U s) := by
    refine top_le_iff.mp fun y _ ↦ ?_
    obtain ⟨V, hV, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
      (TopologicalSpace.Opens.mem_top y)
    let j : Over.mk (V.ι ≫ Y.hom) ⟶ Y := Over.homMk V.ι rfl
    obtain ⟨i, K, _, τ, ⟨z, hz⟩, b, hb⟩ :=
      hcover (Over.mk (V.ι ≫ Y.hom)) hV (F.map j.op s) ⟨y, hy⟩
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    refine hU s i _ (Over.homMk (U := Over.mk (τ ≫ V.ι ≫ Y.hom)) τ rfl ≫ j)
      ⟨b, by rw [op_comp, Functor.map_comp_apply]; exact hb⟩ ⟨z, ?_⟩
    change (τ ≫ V.ι) z = y
    rw [Scheme.Hom.comp_apply]
    exact congrArg V.ι hz
  refine eq_of_openCover hF (Y.left.openCoverOfIsOpenCover (U s) hUtop) fun (i : ι) ↦ ?_
  have key : ∀ (U' : ι → Y.left.Opens) (a' : ∀ i, Over.mk ((U' i).ι ≫ Y.hom) ⟶ W i),
      (∀ i, F.map (a' i).op (u i) =
        F.map (Over.homMk (U := Over.mk ((U' i).ι ≫ Y.hom)) (U' i).ι rfl).op t) →
      (⟨U s, a s⟩ : Σ U : ι → Y.left.Opens, ∀ i, Over.mk ((U i).ι ≫ Y.hom) ⟶ W i) = ⟨U', a'⟩ →
      F.map (a s i).op (u i) =
        F.map (Over.homMk (U := Over.mk ((U s i).ι ≫ Y.hom)) (U s i).ι rfl).op t := by
    rintro _ _ h' ⟨⟩
    exact h' i
  exact (ha s i).symm.trans (key _ _ (ha t) h)

/-- The small-valued case of `exists_representableBy_of_charts`. -/
theorem exists_representableBy_of_charts_of_type {F : (Over T)ᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F) {ι : Type u} (W : ι → Over T)
    (u : ∀ i, F.obj (op (W i)))
    (hmono : ∀ i (Y : Over T), IsAffine Y.left → ∀ a b : Y ⟶ W i,
      F.map a.op (u i) = F.map b.op (u i) → a = b)
    (hopen : ∀ i (Y : Over T), IsAffine Y.left → ∀ (s : F.obj (op Y)) (K : Type u) [Field K]
      (τ : Spec (.of K) ⟶ Y.left),
      (∃ a : Over.mk (τ ≫ Y.hom) ⟶ W i,
        F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (τ ≫ Y.hom)) τ rfl).op s) →
      ∃ V : Y.left.Opens, Set.range τ ⊆ V ∧ ∃ a : Over.mk (V.ι ≫ Y.hom) ⟶ W i,
        F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (V.ι ≫ Y.hom)) V.ι rfl).op s)
    (hcover : ∀ Y : Over T, IsAffine Y.left → ∀ (s : F.obj (op Y)) (y : Y.left),
      ∃ (i : ι) (K : Type u) (_ : Field K) (τ : Spec (.of K) ⟶ Y.left), y ∈ Set.range τ ∧
        ∃ a : Over.mk (τ ≫ Y.hom) ⟶ W i,
          F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (τ ≫ Y.hom)) τ rfl).op s) :
    ∃ (J : Over T) (r : F.RepresentableBy J) (j : ∀ i, W i ⟶ J),
      (∀ i, IsOpenImmersion (j i).left) ∧ (∀ x : J.left, ∃ i, x ∈ Set.range (j i).left) ∧
      ∀ i, r.homEquiv (j i) = u i := by
  let G : Sheaf Scheme.zariskiTopology (Type u) :=
    ⟨total F, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_total hF)⟩
  let f : ∀ i, yoneda.obj (W i).left ⟶ G.1 := fun i ↦
    yonedaEquiv.symm (⟨(W i).hom, u i⟩ : (total F).obj (op (W i).left))
  have hf (i : ι) : IsOpenImmersion.presheaf (f i) := by
    refine MorphismProperty.relative.of_exists fun S g ↦ ?_
    obtain ⟨⟨p, s⟩, hg⟩ : ∃ x : (total F).obj (op S), yonedaEquiv g = x := ⟨_, rfl⟩
    obtain ⟨U, ⟨a, ha⟩, hU⟩ := exists_chart_locus hF (hmono i) (hopen i) (Over.mk p) s
    have hg' {Z : Scheme.{u}} (z : Z ⟶ S) : g.app (op Z) z = (total F).map z.op ⟨p, s⟩ := by
      rw [← hg, map_yonedaEquiv]
    refine ⟨U, yoneda.map a.left, U.ι, IsPullback.of_forall_isPullback_app fun Z ↦
      (Types.isPullback_iff _ _ _ _).mpr ⟨?_, fun c c' h ↦ ?_, fun x z h ↦ ?_⟩, inferInstance⟩
    · ext c
      refine Eq.trans ?_ (hg' _).symm
      refine sigma_ext F ?_ ?_
      · change (c ≫ a.left) ≫ (W i).hom = (c ≫ U.ι) ≫ p
        rw [Category.assoc, Over.w a, Category.assoc]
        rfl
      · let k : Over.mk ((c ≫ a.left) ≫ (W i).hom) ⟶ Over.mk (U.ι ≫ p) := Over.homMk c (by
          change c ≫ U.ι ≫ p = (c ≫ a.left) ≫ (W i).hom
          rw [Category.assoc]
          exact congrArg (c ≫ ·) (Over.w a).symm)
        refine (map_map_eq F _ _ (k ≫ Over.homMk (U := Over.mk (U.ι ≫ p)) (V := Over.mk p) U.ι rfl)
          (Category.id_comp _) s).trans (Eq.trans ?_ (map_map_eq F k a _ rfl (u i)))
        rw [op_comp, Functor.map_comp_apply, ha]
    · exact (cancel_mono U.ι).mp h.2
    · change (total F).map x.op ⟨(W i).hom, u i⟩ = g.app Z z at h
      rw [hg'] at h
      have h₁ : x ≫ (W i).hom = z ≫ p := congrArg Sigma.fst h
      let x' : Over.mk (z ≫ p) ⟶ W i := Over.homMk x h₁
      have hx : F.map x'.op (u i) =
          F.map (Over.homMk (U := Over.mk (z ≫ p)) (V := Over.mk p) z rfl).op s := by
        refine Eq.trans ?_ ((map_snd_eq_of_eq h (Over.mk (z ≫ p)) (𝟙 _)
          ((Category.id_comp _).trans h₁) (Category.id_comp _)).trans ?_)
        · exact (map_map_eq F _ _ _ (Category.id_comp _) _).symm
        · exact map_map_eq F _ _ _ (Category.id_comp _) _
      have hz := hU _ (Over.homMk (U := Over.mk (z ≫ p)) (V := Over.mk p) z rfl) ⟨x', hx⟩
      let c : Z.unop ⟶ U := IsOpenImmersion.lift U.ι z (by rwa [Scheme.Opens.range_ι])
      have hc : c ≫ U.ι = z := IsOpenImmersion.lift_fac _ _ _
      let c' : Over.mk (z ≫ p) ⟶ Over.mk (U.ι ≫ p) := Over.homMk c ((reassoc_of% hc) p)
      have hca : c' ≫ a = x' := injective_of_affine (hmono i) _ _ (by
        rw [op_comp, Functor.map_comp_apply, ha, hx]
        exact map_map_eq F _ _ _ hc s)
      exact ⟨c, congrArg (fun φ ↦ φ.left) hca, hc⟩
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    refine ⟨fun {S} x ↦ ?_⟩
    obtain ⟨p, s⟩ := x
    choose U hU hU' using fun i ↦ exists_chart_locus hF (hmono i) (hopen i) (Over.mk p) s
    have hUtop : TopologicalSpace.IsOpenCover U := by
      refine top_le_iff.mp fun y _ ↦ ?_
      obtain ⟨S₀, hS₀, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
        (TopologicalSpace.Opens.mem_top y)
      let j : Over.mk (S₀.ι ≫ p) ⟶ Over.mk p := Over.homMk S₀.ι rfl
      obtain ⟨i, K, _, τ, ⟨t, ht⟩, b, hb⟩ :=
        hcover (Over.mk (S₀.ι ≫ p)) hS₀ (F.map j.op s) ⟨y, hy⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
      have := hU' i _ (Over.homMk (U := Over.mk (τ ≫ S₀.ι ≫ p)) τ rfl ≫ j)
        ⟨b, by rw [op_comp, Functor.map_comp_apply]; exact hb⟩
      refine this ⟨t, ?_⟩
      change (τ ≫ S₀.ι) t = y
      rw [Scheme.Hom.comp_apply]
      exact congrArg S₀.ι ht
    refine GrothendieckTopology.superset_covering _ ?_
      (Scheme.Cover.mem_grothendieckTopology (S.openCoverOfIsOpenCover U hUtop))
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Y g ⟨(i : ι)⟩
    obtain ⟨a, ha⟩ := hU i
    refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (W i).left) i).app (op (U i).toScheme) a.left, ?_⟩
    change (Sigma.ι (fun i ↦ yoneda.obj (W i).left) i ≫ Sigma.desc f).app _ a.left = _
    rw [Sigma.ι_desc]
    refine sigma_ext F (Over.w a) ?_
    refine (map_map_eq F _ _ (Over.homMk (U := Over.mk (a.left ≫ (W i).hom))
      (V := Over.mk ((U i).ι ≫ p)) (𝟙 _) ((Category.id_comp _).trans (Over.w a).symm) ≫
      Over.homMk (U := Over.mk ((U i).ι ≫ p)) (V := Over.mk p) (U i).ι rfl) rfl s).trans ?_
    rw [op_comp, Functor.map_comp_apply, ← ha]
    exact map_map_eq F _ _ _ (Category.id_comp _) _
  let r := Scheme.LocalRepresentability.representableBy hf
  have hr (i : ι) : r.homEquiv (Scheme.LocalRepresentability.toGlued hf i) =
      (⟨(W i).hom, u i⟩ : (total F).obj (op (W i).left)) :=
    (Scheme.LocalRepresentability.yonedaGluedToSheaf_app_toGlued hf).trans
      (Equiv.apply_symm_apply _ _)
  refine ⟨_, representableByOfTotal r, fun i ↦ (representableByOfTotal r).homEquiv.symm (u i),
    fun i ↦ ?_, fun x ↦ ?_, fun i ↦ Equiv.apply_symm_apply _ _⟩
  · rw [representableByOfTotal_homEquiv_symm_left, ← hr i, Equiv.symm_apply_apply]
    infer_instance
  · obtain ⟨i, y, hy⟩ := (Scheme.LocalRepresentability.glueData hf).ι_jointly_surjective x
    refine ⟨i, y, ?_⟩
    rw [representableByOfTotal_homEquiv_symm_left, ← hr i, Equiv.symm_apply_apply]
    exact hy

/-- A Zariski sheaf on schemes over `T` with a covering family of monomorphic open charts is
represented by a scheme covered by the charts as open subschemes. -/
theorem exists_representableBy_of_charts
    (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F) {ι : Type u} (W : ι → Over T)
    (u : ∀ i, F.obj (op (W i)))
    (hmono : ∀ i (Y : Over T), IsAffine Y.left → ∀ a b : Y ⟶ W i,
      F.map a.op (u i) = F.map b.op (u i) → a = b)
    (hopen : ∀ i (Y : Over T), IsAffine Y.left → ∀ (s : F.obj (op Y)) (K : Type u) [Field K]
      (τ : Spec (.of K) ⟶ Y.left),
      (∃ a : Over.mk (τ ≫ Y.hom) ⟶ W i,
        F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (τ ≫ Y.hom)) τ rfl).op s) →
      ∃ V : Y.left.Opens, Set.range τ ⊆ V ∧ ∃ a : Over.mk (V.ι ≫ Y.hom) ⟶ W i,
        F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (V.ι ≫ Y.hom)) V.ι rfl).op s)
    (hcover : ∀ Y : Over T, IsAffine Y.left → ∀ (s : F.obj (op Y)) (y : Y.left),
      ∃ (i : ι) (K : Type u) (_ : Field K) (τ : Spec (.of K) ⟶ Y.left), y ∈ Set.range τ ∧
        ∃ a : Over.mk (τ ≫ Y.hom) ⟶ W i,
          F.map a.op (u i) = F.map (Over.homMk (U := Over.mk (τ ≫ Y.hom)) τ rfl).op s) :
    ∃ (J : Over T) (r : F.RepresentableBy J) (j : ∀ i, W i ⟶ J),
      (∀ i, IsOpenImmersion (j i).left) ∧ (∀ x : J.left, ∃ i, x ∈ Set.range (j i).left) ∧
      ∀ i, r.homEquiv (j i) = u i := by
  have : FunctorToTypes.Small.{u} F := fun Y ↦ small_of_charts hF W u hmono hopen hcover Y.unop
  let e (Y : Over T) : F.obj (op Y) ≃ (FunctorToTypes.shrink.{u} F).obj (op Y) := equivShrink _
  let F' : (Over T)ᵒᵖ ⥤ Type u := FunctorToTypes.shrink.{u} F
  have he {X Y : Over T} (f : Y ⟶ X) (x : F.obj (op X)) :
      F'.map f.op (e X x) = e Y (F.map f.op x) :=
    congrArg (fun z ↦ e Y (F.map f.op z)) ((e X).symm_apply_apply x)
  have hiff {X X' Y : Over T} (f : Y ⟶ X) (g : Y ⟶ X') (x : F.obj (op X)) (s : F'.obj (op X')) :
      F'.map f.op (e X x) = F'.map g.op s ↔ F.map f.op x = F.map g.op ((e X').symm s) := by
    rw [← (e X').apply_symm_apply s, he, he, EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
  obtain ⟨J, r, j, h₁, h₂, h₃⟩ := exists_representableBy_of_charts_of_type (F := F')
    ((Presieve.isSheaf_iff_of_nat_equiv (fun X ↦ e X)
      fun X Y f x ↦ (he f x).symm).mp hF) W (fun i ↦ e (W i) (u i))
    (fun i Y hY a b h ↦ hmono i Y hY a b ((e Y).injective ((he a _).symm.trans (h.trans (he b _)))))
    (fun i Y hY s K _ τ ⟨a, h⟩ ↦ by
      obtain ⟨V, hV, b, hb⟩ := hopen i Y hY ((e Y).symm s) K τ ⟨a, (hiff _ _ _ _).mp h⟩
      exact ⟨V, hV, b, (hiff _ _ _ _).mpr hb⟩)
    (fun Y hY s y ↦ by
      obtain ⟨i, K, hK, τ, hy, a, h⟩ := hcover Y hY ((e Y).symm s) y
      exact ⟨i, K, hK, τ, hy, a, (hiff _ _ _ _).mpr h⟩)
  refine ⟨J, { homEquiv := fun {Y} ↦ r.homEquiv.trans (e Y).symm
               homEquiv_comp := fun {X Y} f g ↦ ?_ },
    j, h₁, h₂, fun i ↦ (congrArg (e (W i)).symm (h₃ i)).trans ((e (W i)).symm_apply_apply _)⟩
  refine (congrArg (e X).symm (r.homEquiv_comp f g)).trans ((e X).symm_apply_eq.mpr ?_)
  change F'.map f.op (r.homEquiv g) = _
  rw [← he, Equiv.trans_apply, Equiv.apply_symm_apply]

end AlgebraicGeometry.RepresentableLocal
