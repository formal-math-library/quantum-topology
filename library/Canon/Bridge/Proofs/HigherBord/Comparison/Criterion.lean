import Canon.Bridge.Proofs.HigherBord.Comparison.Faces
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluedKan
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Smooth families model continuous families

In a model of families the restriction of smooth families over extended simplices to continuous
families over topological simplices is a weak equivalence.  The roomy smooth families form a Kan
complex, since a horn extends by a retraction to a roomy family smooth on its hyperplanes, which
is smoothed relative to them; they include into all smooth families by a homotopy equivalence; and
lifting problems against boundaries are solved in the same way after shrinking.

## Main results

* `HigherBord.FamilyModel.isWeakEquivalence_restrict`
-/

open CategoryTheory Opposite Simplicial MonoidalCategory Set HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace HigherBord.FamilyModel

/-- A map out of a standard simplex is determined by the image of its top simplex. -/
theorem app_objEquiv_symm {X : SSet.{0}} {n : ℕ} {L : SimplexCategoryᵒᵖ}
    (τ : (Δ[n] : SSet.{0}) ⟶ X) (f : L.unop ⟶ ⦋n⦌) :
    τ.app L (SSet.stdSimplex.objEquiv.symm f) = X.map f.op (SSet.yonedaEquiv τ) := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
  rfl

variable (F : FamilyModel)

/-- The continuous families form a Kan complex. -/
theorem kanComplex_cont : SSet.KanComplex F.cont := by
  refine Canon.kanComplex_of_glue
    (value := fun {l} x s ↦ ⟨fun _ ↦ x.1 s, F.isFamily_comp x.2 (ContinuousMap.const _ s)⟩)
    (fun _ _ _ ↦ rfl)
    (fun {l x y} h ↦ Subtype.ext <| funext fun s ↦
      congrFun (congrArg Subtype.val (h s)) (stdSimplex.vertex 0))
    fun {l l' ι} _ C hC hcov r σ _ hov ↦ ?_
  choose j hj using hcov
  let v : Canon.TopologicalSimplex l' → F.Member := fun x ↦ (σ (j x)).1 (r (j x) ⟨x, hj x⟩)
  have hv : ∀ i (x : C i), v x.1 = (σ i).1 (r i x) := fun i x ↦
    congrFun (congrArg Subtype.val (hov (j x.1) i x.1 (hj x.1) x.2)) (stdSimplex.vertex 0)
  refine ⟨⟨v, F.isFamily_glue C hC (fun x ↦ ⟨j x, hj x⟩) fun i ↦ ?_⟩, fun i x ↦
    Subtype.ext (funext fun _ ↦ hv i x)⟩
  rw [show (fun x : C i ↦ v x.1) = (σ i).1 ∘ r i from funext (hv i)]
  exact F.isFamily_comp (σ i).2 (r i)

/-- The roomy smooth families form a Kan complex. -/
theorem kanComplex_roomy : SSet.KanComplex (F.roomy : SSet.{0}) := by
  classical
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {σ _} _ ↦ ?_⟩
  have hΛ : ∀ {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n + 1⦌) (j : Fin (n + 2)), j ≠ i → j ∉ range α.toOrderHom →
      SSet.stdSimplex.objEquiv.symm α ∈ (SSet.horn.{0} (n + 1) i).obj (op ⦋m⦌) :=
    fun α j hji hj ↦ (SSet.mem_horn_iff_notMem_range _ _).2 ⟨j, hji, hj⟩
  choose m δ hδ hδr using fun j : {j : Fin (n + 2) // j ≠ i} ↦
    Canon.TopologicalSimplex.exists_face_range (Finset.univ.erase j.1)
      ⟨i, Finset.mem_erase.2 ⟨j.2.symm, Finset.mem_univ i⟩⟩
  have hδj : ∀ j, range (δ j).toOrderHom = {k | k ≠ j.1} := fun j ↦ by
    rw [hδr j]
    ext k
    simp
  have hδΛ : ∀ j : {j : Fin (n + 2) // j ≠ i},
      SSet.stdSimplex.objEquiv.symm (δ j) ∈ (SSet.horn.{0} (n + 1) i).obj (op ⦋m j⦌) :=
    fun j ↦ hΛ _ j.1 j.2 (by simp [hδj j])
  let j₀ : {j : Fin (n + 2) // j ≠ i} := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
  obtain ⟨b, hb⟩ := exists_value (σ ≫ F.roomy.ι)
    (((σ.app _ ⟨_, hδΛ j₀⟩).1).1 (ExtSimplex.vertex 0))
  obtain ⟨r, hr, hfix⟩ := ExtSimplex.exists_retraction_horn i
  let C : {j : Fin (n + 2) // j ≠ i} → Set (ExtSimplex (n + 1)) := fun j ↦ {s | (r s).1 j.1 = 0}
  have hC : ∀ j, IsClosed (C j) := fun j ↦
    isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp r.continuous))
      continuous_const
  have hcov : ∀ s, ∃ j, s ∈ C j := fun s ↦ by
    obtain ⟨j, hji, hj⟩ := hr s
    exact ⟨⟨j, hji⟩, hj⟩
  have hw : F.IsFamily (b ∘ r) := F.isFamily_glue C hC hcov fun j ↦
    comp_retraction_face F.isFamily_comp (b := b) (r.comp ⟨Subtype.val, continuous_subtype_val⟩)
      j.1 (fun s ↦ s.2) (hδ j) (hδj j)
      ((hb _ _ (hδΛ j)).symm ▸ F.isFamily_of_isSmooth ((σ ≫ F.roomy.ι).app _ ⟨_, hδΛ j⟩).2)
  have hw' : F.IsRoomy (b ∘ r) := F.isRoomy_glue C hC hcov fun j ↦
    comp_retraction_face F.isRoomy_comp (b := b) (r.comp ⟨Subtype.val, continuous_subtype_val⟩)
      j.1 (fun s ↦ s.2) (hδ j) (hδj j)
      ((hb _ _ (hδΛ j)).symm ▸ (σ.app _ ⟨_, hδΛ j⟩).2)
  have hfix' : ∀ {k : ℕ} (f : Fin (k + 1) → Fin (n + 2)) (j : Fin (n + 2)), j ≠ i →
      j ∉ range f → ∀ t : ExtSimplex k, r (ExtSimplex.map f t) = ExtSimplex.map f t :=
    fun f j hji hj t ↦ hfix _ ⟨j, hji, ExtSimplex.map_eq_zero_of_notMem_range t hj⟩
  obtain ⟨W, -, -, hW, hW', hWfix⟩ := F.exists_smoothing (Finset.univ.erase i) hw hw'
    fun j hj k f hjf ↦ by
      have hf := hΛ (SimplexCategory.Hom.mk f) j (Finset.mem_erase.1 hj).1 hjf
      rw [show (b ∘ r) ∘ ExtSimplex.map f = b ∘ ExtSimplex.map f from
        funext fun t ↦ congrArg b (hfix' f j (Finset.mem_erase.1 hj).1 hjf t)]
      exact (hb _ _ hf).symm ▸ ((σ ≫ F.roomy.ι).app _ ⟨_, hf⟩).2
  let w : (F.roomy : SSet.{0}) _⦋n + 1⦌ := ⟨⟨fun s ↦ W (s, 1), hW⟩, hW'⟩
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm w, ?_, by subsingleton⟩
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ j ∉ range α.toOrderHom := by
    obtain ⟨j, hji, hj⟩ := (SSet.mem_horn_iff_notMem_range _ _).1 hx
    exact ⟨j, hji, hj⟩
  refine Subtype.ext (Subtype.ext (funext fun t ↦ ?_))
  change W (ExtSimplex.map α.toOrderHom t, 1) = _
  rw [hWfix j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) _ 1
      (ExtSimplex.map_eq_zero_of_notMem_range t hj), Function.comp_apply,
    hfix' _ j hji hj]
  exact congrFun (hb _ α hx) t

/-- The roomy smooth families include into the smooth ones by a weak equivalence. -/
theorem isWeakEquivalence_roomy_ι : Canon.IsWeakEquivalence F.roomy.ι := by
  let g : F.smooth ⟶ (F.roomy : SSet.{0}) :=
    SSet.Subcomplex.lift (SSet.ι₁ ≫ F.smoothShrink ![0, 1]) (by
      rintro L _ ⟨v, rfl⟩
      show F.IsRoomy ((SSet.ι₁ ≫ F.smoothShrink ![0, 1]).app L v).1
      rw [funext (F.ι₁_smoothShrink ![0, 1] L v)]
      exact F.isRoomy_shrink_one (F.isFamily_of_isSmooth v.2))
  have hg : ∀ L (v : F.smooth.obj L) s, (g.app L v).1.1 s = F.shrink 1 (v.1 s) := fun L v ↦
    F.ι₁_smoothShrink ![0, 1] L v
  refine .of_homotopy_inverse F.roomy.ι g
    { h := F.roomyShrink ![1, 0]
      h₀ := ?_
      h₁ := ?_
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }
    { h := F.smoothShrink ![1, 0]
      h₀ := ?_
      h₁ := ?_
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
      Subtype.ext <| Subtype.ext <| funext fun s ↦ ?_
    exact (F.ι₀_smoothShrink ![1, 0] L v.1 s).trans (hg L v.1 s).symm
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
      Subtype.ext <| Subtype.ext <| funext fun s ↦ ?_
    exact (F.ι₁_smoothShrink ![1, 0] L v.1 s).trans (F.shrink_zero _)
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
      Subtype.ext <| funext fun s ↦ ?_
    exact (F.ι₀_smoothShrink ![1, 0] L v s).trans (hg L v s).symm
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
      Subtype.ext <| funext fun s ↦ ?_
    exact (F.ι₁_smoothShrink ![1, 0] L v s).trans (F.shrink_zero _)

/-- The restriction of roomy smooth families is a weak equivalence. -/
theorem isWeakEquivalence_roomy_restrict :
    Canon.IsWeakEquivalence (F.roomy.ι ≫ F.restrict) := by
  classical
  have := F.kanComplex_roomy
  have := F.kanComplex_cont
  refine Canon.isWeakEquivalence_of_deformed_lifts _ (F.roomyShrink ![0, 1])
    (F.continuousShrink ![0, 1])
    (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
      Subtype.ext <| Subtype.ext <| funext fun s ↦
        (F.ι₀_smoothShrink ![0, 1] L v.1 s).trans (F.shrink_zero _))
    (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
      (F.ι₀_continuousShrink ![0, 1] L v s).trans (F.shrink_zero _)) rfl
    fun l σ τ hστ ↦ ?_
  -- the shrunk problem: a roomy family with smooth roomy values on the faces
  let σ₁ : (∂Δ[l] : SSet.{0}) ⟶ (F.roomy : SSet.{0}) :=
    σ ≫ SSet.ι₁ ≫ F.roomyShrink ![0, 1]
  let c : F.cont _⦋l⦌ :=
    (SSet.ι₁ ≫ F.continuousShrink ![0, 1]).app _ (SSet.yonedaEquiv τ)
  have hc : F.IsRoomy c.1 := by
    rw [show c.1 = _ from funext (F.ι₁_continuousShrink ![0, 1] (op ⦋l⦌) (SSet.yonedaEquiv τ))]
    exact F.isRoomy_shrink_one (SSet.yonedaEquiv τ).2
  have hσc : ∀ {m : ℕ} (α : ⦋m⦌ ⟶ ⦋l⦌)
      (h : SSet.stdSimplex.objEquiv.symm α ∈ (SSet.boundary.{0} l).obj (op ⦋m⦌)) t,
      (σ₁.app (op ⦋m⦌) ⟨_, h⟩).1.1 (stdToExt t) = c.1 (Canon.TopologicalSimplex.map α t) := by
    intro m α h t
    have e : ((σ.app (op ⦋m⦌) ⟨_, h⟩).1).1 (stdToExt t) =
        (SSet.yonedaEquiv τ).1 (Canon.TopologicalSimplex.map α t) := by
      have h1 := congr_arg (fun f ↦ (f.app (op ⦋m⦌) ⟨_, h⟩).1 t) hστ
      refine h1.trans ?_
      exact congrFun (congrArg Subtype.val (app_objEquiv_symm τ α)) t
    exact ((F.ι₁_smoothShrink ![0, 1] _ _ (stdToExt t)).trans
      (congrArg (F.shrink 1) e)).trans
      (F.ι₁_continuousShrink ![0, 1] (op ⦋l⦌) (SSet.yonedaEquiv τ) _).symm
  obtain ⟨b, hb⟩ := exists_value (σ₁ ≫ F.roomy.ι) (c.1 (stdSimplex.vertex 0))
  let d : ExtSimplex l → F.Member := fun s ↦ if h : ∀ j, 0 ≤ s.1 j then c.1 ⟨s.1, h, s.2⟩ else b s
  -- on the face hyperplanes it is read off the boundary
  have hd : ∀ {k : ℕ} (f : ⦋k⦌ ⟶ ⦋l⦌) (j : Fin (l + 1)), j ∉ range f.toOrderHom →
      ∀ t, d (ExtSimplex.map f.toOrderHom t) = b (ExtSimplex.map f.toOrderHom t) := by
    intro k f j hj t
    simp only [d]
    split_ifs with hpos
    · obtain ⟨a, δ, u, hδ, hr, hu⟩ := ExtSimplex.exists_support (ExtSimplex.map f.toOrderHom t)
      have hδb : SSet.stdSimplex.objEquiv.symm δ ∈ (SSet.boundary.{0} l).obj (op ⦋a⦌) :=
        fun hs ↦ (hr.le (hs j)) (ExtSimplex.map_eq_zero_of_notMem_range t hj)
      have hu0 : ∀ i, 0 ≤ u.1 i := fun i ↦ by
        rw [← ExtSimplex.map_apply hδ u i, hu]
        exact hpos _
      refine Eq.trans (congrArg c.1 (Subtype.ext ?_)) ((hσc δ hδb ⟨u.1, hu0, u.2⟩).symm.trans
        ((congrFun (hb _ δ hδb) u).symm.trans (congrArg b hu)))
      exact (congrArg Subtype.val hu).symm.trans
        (congrArg Subtype.val (stdToExt_map δ ⟨u.1, hu0, u.2⟩)).symm
    · rfl
  have hΔ : ∀ t : Canon.TopologicalSimplex l, d (stdToExt t) = c.1 t := fun t ↦ by
    simp only [d]
    rw [dif_pos (show ∀ j, 0 ≤ (stdToExt t).1 j from t.2.1)]
    rfl
  obtain ⟨r, hr, hfix⟩ := ExtSimplex.exists_retraction_boundary l
  choose m δ hδ hδr using fun j : {j : Fin (l + 1) // (Finset.univ.erase j).Nonempty} ↦
    Canon.TopologicalSimplex.exists_face_range (Finset.univ.erase j.1) j.2
  have hδj : ∀ j, range (δ j).toOrderHom = {k | k ≠ j.1} := fun j ↦ by
    rw [hδr j]
    ext k
    simp
  have hδb : ∀ j : {j : Fin (l + 1) // (Finset.univ.erase j).Nonempty},
      SSet.stdSimplex.objEquiv.symm (δ j) ∈ (SSet.boundary.{0} l).obj (op ⦋m j⦌) :=
    fun j hs ↦ (hδj j).le (hs j.1) rfl
  let C : Option {j : Fin (l + 1) // (Finset.univ.erase j).Nonempty} → Set (ExtSimplex l) :=
    fun o ↦ o.elim {s | ∀ j, 0 ≤ (r s).1 j} fun j ↦ {s | (r s).1 j.1 = 0}
  have hrj : ∀ j, Continuous fun s ↦ (r s).1 j := fun j ↦
    (continuous_apply j).comp (continuous_subtype_val.comp r.continuous)
  have hC : ∀ o, IsClosed (C o) := by
    rintro (_ | j)
    · simp only [C, Option.elim, Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_le continuous_const (hrj j)
    · exact isClosed_eq (hrj j.1) continuous_const
  have hcov : ∀ s, ∃ o, s ∈ C o := fun s ↦ by
    rcases hr s with h | ⟨j, hj⟩
    · exact ⟨none, h⟩
    · exact ⟨some ⟨j, ExtSimplex.nonempty_erase_of_eq_zero hj⟩, hj⟩
  have hglue : ∀ (p : ∀ {P : Type} [TopologicalSpace P], (P → F.Member) → Prop)
      (hp : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {v : P → F.Member}, p v →
        ∀ φ : C(Q, P), p (v ∘ φ)),
      p c.1 → (∀ j, p ((σ₁ ≫ F.roomy.ι).app _ ⟨_, hδb j⟩).1) →
        ∀ o, p fun x : C o ↦ (d ∘ r) x := by
    rintro p hp hc hj (_ | j)
    · let u : C(C none, Canon.TopologicalSimplex l) :=
        ⟨fun x ↦ ⟨(r x.1).1, x.2, (r x.1).2⟩, Continuous.subtype_mk (continuous_subtype_val.comp
          (r.continuous.comp continuous_subtype_val)) _⟩
      rw [show (fun x : C none ↦ (d ∘ r) x) = c.1 ∘ u from funext fun x ↦ dif_pos x.2]
      exact hp hc u
    · refine comp_retraction_face hp (b := d) (r.comp ⟨Subtype.val, continuous_subtype_val⟩)
        j.1 (fun s ↦ s.2) (hδ j) (hδj j) ?_
      rw [show d ∘ ExtSimplex.map (δ j).toOrderHom = _ from
        (funext (hd (δ j) j.1 (by simp [hδj j]))).trans (hb _ _ (hδb j))]
      exact hj j
  have hw : F.IsFamily (d ∘ r) := F.isFamily_glue C hC hcov
    (hglue F.IsFamily F.isFamily_comp c.2 fun j ↦
      F.isFamily_of_isSmooth ((σ₁ ≫ F.roomy.ι).app _ ⟨_, hδb j⟩).2)
  have hw' : F.IsRoomy (d ∘ r) := F.isRoomy_glue C hC hcov
    (hglue F.IsRoomy F.isRoomy_comp hc fun j ↦ (σ₁.app _ ⟨_, hδb j⟩).2)
  have hface : ∀ {k : ℕ} (f : ⦋k⦌ ⟶ ⦋l⦌) (j : Fin (l + 1)), j ∉ range f.toOrderHom → ∀ t,
      (d ∘ r) (ExtSimplex.map f.toOrderHom t) = b (ExtSimplex.map f.toOrderHom t) :=
    fun f j hj t ↦
      (congrArg d (hfix _ (Or.inr ⟨j, ExtSimplex.map_eq_zero_of_notMem_range t hj⟩))).trans
      (hd f j hj t)
  obtain ⟨W, hW, hW₀, hW₁, hW₁', hWfix⟩ := F.exists_smoothing Finset.univ hw hw'
    fun j _ k f hjf ↦ by
      have hf : SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f) ∈
          (SSet.boundary.{0} l).obj (op ⦋k⦌) := fun hs ↦ hjf (hs j)
      rw [show (d ∘ r) ∘ ExtSimplex.map f = _ from
        (funext (hface (SimplexCategory.Hom.mk f) j hjf)).trans (hb _ _ hf)]
      exact ((σ₁ ≫ F.roomy.ι).app _ ⟨_, hf⟩).2
  have hWb : ∀ {k : ℕ} (f : ⦋k⦌ ⟶ ⦋l⦌)
      (h : SSet.stdSimplex.objEquiv.symm f ∈ (SSet.boundary.{0} l).obj (op ⦋k⦌)) t τ',
      W (ExtSimplex.map f.toOrderHom t, τ') = (σ₁.app _ ⟨_, h⟩).1.1 t := fun f h t τ' ↦ by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ range f.toOrderHom := not_forall.1 h
    rw [hWfix j (Finset.mem_univ j) _ τ' (ExtSimplex.map_eq_zero_of_notMem_range t hj),
      hface f j hj]
    exact congrFun (hb _ f h) t
  -- the lift and the homotopy
  let G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ F.cont :=
    { app := fun L ↦ ↾fun z ↦
        ⟨fun t ↦ W (ExtSimplex.map (SSet.stdSimplex.asOrderHom z.1) (stdToExt t),
            projIcc 0 1 zero_le_one
              (ExtSimplex.affine (edgeValue ![0, 1] z.2) (stdToExt t))),
          F.isFamily_comp hW
            ⟨fun t ↦ (_, _), ((ExtSimplex.continuous_map _).comp continuous_stdToExt).prodMk
              (continuous_projIcc.comp
                ((affineMap (edgeValue ![0, 1] z.2)).continuous.comp continuous_stdToExt))⟩⟩
      naturality := fun L M α ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <|
        funext fun t ↦ by
          refine congrArg W (Prod.ext ?_ (congrArg (projIcc 0 1 zero_le_one) ?_))
          · exact (ExtSimplex.map_comp _ (SSet.stdSimplex.asOrderHom z.1) _).trans
              (congrArg _ (stdToExt_map α.unop t).symm)
          · exact ((congrArg (ExtSimplex.affine (edgeValue ![0, 1] z.2))
              (stdToExt_map α.unop t)).trans (ExtSimplex.affine_map α.unop.toOrderHom
                (edgeValue ![0, 1] z.2) _)).symm }
  refine ⟨SSet.yonedaEquiv.symm ⟨⟨fun s ↦ W (s, 1), hW₁⟩, hW₁'⟩, G,
    CartesianMonoidalCategory.fst _ _ ≫ σ₁, rfl, ?_, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ ?_
    obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    exact Subtype.ext (Subtype.ext (funext fun t ↦ (hWb f hx t 1).symm))
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    refine Subtype.ext (funext fun t ↦ ?_)
    have e0 : projIcc (0 : ℝ) 1 zero_le_one
        (ExtSimplex.affine (fun _ ↦ (0 : ℝ)) (stdToExt t)) = 0 := by
      rw [ExtSimplex.affine_zero]
      exact Set.projIcc_left zero_le_one
    refine ((congrArg (fun u ↦ W (ExtSimplex.map f.toOrderHom (stdToExt t), u)) e0).trans
      ((hW₀ _).trans ?_))
    rw [← stdToExt_map, Function.comp_apply, hfix _ (Or.inl ?_), hΔ]
    · exact (F.ι₁_continuousShrink ![0, 1] _ _ _).trans
        ((F.ι₁_continuousShrink ![0, 1] _ (τ.app L (SSet.stdSimplex.objEquiv.symm f)) t).trans
          (congrArg (F.shrink 1)
            (congrFun (congrArg Subtype.val (app_objEquiv_symm τ f)) t))).symm
    · exact (Canon.TopologicalSimplex.map f t).2.1
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    refine Subtype.ext (funext fun t ↦ ?_)
    have e1 : projIcc (0 : ℝ) 1 zero_le_one
        (ExtSimplex.affine (fun _ ↦ (1 : ℝ)) (stdToExt t)) = 1 := by
      rw [ExtSimplex.affine_one]
      exact Set.projIcc_right zero_le_one
    exact congrArg (fun u ↦ W (ExtSimplex.map f.toOrderHom (stdToExt t), u)) e1
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, φ⟩ ↦ ?_
    obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    exact Subtype.ext (funext fun t ↦ hWb f hx (stdToExt t) _)

/-- In a model of families the restriction of smooth families to topological simplices is a weak
equivalence. -/
theorem isWeakEquivalence_restrict : Canon.IsWeakEquivalence F.restrict :=
  (Canon.IsWeakEquivalence.comp_iff_right F.isWeakEquivalence_roomy_ι).1
    F.isWeakEquivalence_roomy_restrict

end HigherBord.FamilyModel
