import Canon.Lemmas.ComplementaryLemmas.SectionsTStructure
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.Stable.ZeroCategory

/-!
# A triangle with a collapsed edge

Let `collapsedTriangle` be the triangle `Δ[2]` with its edge from `1` to `2` collapsed to a point.
Its projection to `Δ[1]` has points as fibres, and every edge of `Δ[1]` has an associated functor
between these fibres, although `collapsedTriangle` is not an infinity-category. So a family of
infinity-categories with functors between them is a coCartesian fibration only if this is asked for.

## Main results

* `ComplementaryLemmas.CollapsedTriangle.isTerminalFibre`: the fibres are points.
* `ComplementaryLemmas.CollapsedTriangle.exists_isAssociatedFunctor`: every edge has an associated functor.
* `ComplementaryLemmas.CollapsedTriangle.not_quasicategory`: the whole is not an infinity-category.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace ComplementaryLemmas.CollapsedTriangle

/-- A labelling of the edges of a simplex `φ` of `Δ[1]`: the edges in a fibre have label zero, and
the labels of the other edges grow with the end of the edge. -/
structure IsLabelling {n : SimplexCategory} (φ : n ⟶ ⦋1⦌) (c : (⦋1⦌ ⟶ n) → Fin 2) : Prop where
  /-- The edges in a fibre have label zero. -/
  eq_zero : ∀ e : ⦋1⦌ ⟶ n,
    φ.toOrderHom (e.toOrderHom 0) = φ.toOrderHom (e.toOrderHom 1) → c e = 0
  /-- The labels of the other edges grow with the end of the edge. -/
  mono : ∀ e e' : ⦋1⦌ ⟶ n, φ.toOrderHom (e.toOrderHom 0) ≠ φ.toOrderHom (e.toOrderHom 1) →
    φ.toOrderHom (e'.toOrderHom 0) ≠ φ.toOrderHom (e'.toOrderHom 1) →
      e.toOrderHom 1 ≤ e'.toOrderHom 1 → c e ≤ c e'

/-- The triangle with its edge from `1` to `2` collapsed. -/
abbrev collapsedTriangle : SSet.{0} where
  obj n := {s : (n.unop ⟶ ⦋1⦌) × ((⦋1⦌ ⟶ n.unop) → Fin 2) // IsLabelling s.1 s.2}
  map θ := ↾fun s => ⟨(θ.unop ≫ s.1.1, fun e => s.1.2 (e ≫ θ.unop)),
    fun _ he => s.2.eq_zero _ he,
    fun _ _ he he' h => s.2.mono _ _ he he' (θ.unop.toOrderHom.monotone h)⟩
  map_id _ := ConcreteCategory.ext_apply fun s =>
    Subtype.ext (Prod.ext (Category.id_comp _)
      (funext fun e => congrArg s.1.2 (Category.comp_id e)))
  map_comp f g := ConcreteCategory.ext_apply fun s =>
    Subtype.ext (Prod.ext (Category.assoc _ _ _)
      (funext fun e => congrArg s.1.2 (Category.assoc e g.unop f.unop).symm))

/-- The projection to the interval. -/
def proj : collapsedTriangle ⟶ Δ[1] where
  app _ := ↾fun s => stdSimplex.objEquiv.symm s.1.1
  naturality _ _ _ := rfl

section Horn

variable {m : ℕ} {A : (Δ[m] : SSet.{0}).Subcomplex} (σ₀ : (A : SSet.{0}) ⟶ collapsedTriangle)

open Classical in
/-- The labels that a map on `A` gives to the edges in `A`, and zero for the other edges. -/
noncomputable def label (e : ⦋1⦌ ⟶ ⦋m⦌) : Fin 2 :=
  if he : stdSimplex.objEquiv.symm e ∈ A.obj (op ⦋1⦌) then (σ₀.app _ ⟨_, he⟩).1.2 (𝟙 _) else 0

/-- The labels of the edges of a simplex in `A`. -/
theorem label_comp {n : SimplexCategory} (x : n ⟶ ⦋m⦌)
    (hx : stdSimplex.objEquiv.symm x ∈ A.obj (op n)) (e : ⦋1⦌ ⟶ n) :
    label σ₀ (e ≫ x) = (σ₀.app _ ⟨_, hx⟩).1.2 e := by
  have he : stdSimplex.objEquiv.symm (e ≫ x) ∈ A.obj (op ⦋1⦌) := A.map e.op hx
  rw [label, dif_pos he]
  exact (congrArg (fun s => s.1.2 (𝟙 _)) (NatTrans.naturality_apply σ₀ e.op ⟨_, hx⟩)).trans
    (congrArg (σ₀.app _ ⟨_, hx⟩).1.2 (Category.id_comp e))

variable {σ₀}

/-- A map on `A` over a simplex of `Δ[1]` sends a face in `A` over the face of that simplex. -/
theorem shape_app {τ : Δ[m] ⟶ Δ[1]} (h : σ₀ ≫ proj = A.ι ≫ τ) {n : SimplexCategory}
    (x : n ⟶ ⦋m⦌) (hx : stdSimplex.objEquiv.symm x ∈ A.obj (op n)) :
    (σ₀.app _ ⟨_, hx⟩).1.1 = x ≫ stdSimplex.objEquiv (SSet.yonedaEquiv τ) := by
  apply stdSimplex.objEquiv.symm.injective
  refine (congrArg (fun f => f.app (op n) ⟨stdSimplex.objEquiv.symm x, hx⟩) h).trans ?_
  change τ.app _ (stdSimplex.objEquiv.symm x) = _
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
  rfl

/-- In a triangle in `A` with its first vertex over `0` and its last vertex over `1`, the labels of
the edges to the last vertex grow. -/
theorem label_le {τ : Δ[m] ⟶ Δ[1]} (h : σ₀ ≫ proj = A.ι ≫ τ) {n : SimplexCategory}
    (x : n ⟶ ⦋m⦌) (hx : stdSimplex.objEquiv.symm x ∈ A.obj (op n)) (e e' : ⦋1⦌ ⟶ n)
    (he : (stdSimplex.objEquiv (SSet.yonedaEquiv τ)).toOrderHom ((e ≫ x).toOrderHom 0) ≠
      (stdSimplex.objEquiv (SSet.yonedaEquiv τ)).toOrderHom ((e ≫ x).toOrderHom 1))
    (he' : (stdSimplex.objEquiv (SSet.yonedaEquiv τ)).toOrderHom ((e' ≫ x).toOrderHom 0) ≠
      (stdSimplex.objEquiv (SSet.yonedaEquiv τ)).toOrderHom ((e' ≫ x).toOrderHom 1))
    (hee : e.toOrderHom 1 ≤ e'.toOrderHom 1) : label σ₀ (e ≫ x) ≤ label σ₀ (e' ≫ x) := by
  rw [label_comp σ₀ x hx, label_comp σ₀ x hx]
  refine (σ₀.app _ ⟨_, hx⟩).2.mono _ _ ?_ ?_ hee
  · rw [shape_app h x hx]; exact he
  · rw [shape_app h x hx]; exact he'

end Horn

/-- An edge with label zero is coCartesian. -/
theorem isCoCartesianEdge {e : collapsedTriangle _⦋1⦌} (he : e.1.2 (𝟙 _) = 0) :
    InfinityCat.IsCoCartesianEdge proj e := by
  intro n σ₀ τ h h₁
  set φ := stdSimplex.objEquiv (SSet.yonedaEquiv τ) with hφ
  let z (j : Fin (n + 3)) : ⦋1⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.mkOfLe 0 j (Fin.zero_le j)
  let t (i j : Fin (n + 3)) (hij : i ≤ j) : ⦋2⦌ ⟶ ⦋n + 2⦌ :=
    SimplexCategory.mkOfLeComp 0 i j (Fin.zero_le i) hij
  have ht (i j : Fin (n + 3)) (hij : i ≤ j) (k : Fin (n + 3)) (h0 : k ≠ 0) (hi : k ≠ i)
      (hj : k ≠ j) : stdSimplex.objEquiv.symm (t i j hij) ∈ (Λ[n + 2, 0].obj (op ⦋2⦌)) := by
    refine (mem_horn_iff_notMem_range _ _).2 ⟨k, h0, ?_⟩
    rintro ⟨a, ha⟩
    fin_cases a
    exacts [h0 ha.symm, hi ha.symm, hj ha.symm]
  have hz : label σ₀ (z 1) = 0 := by
    have h2 : (InfinityCat.hornInitialEdge n).1 = stdSimplex.objEquiv.symm (z 1) :=
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    have h' : stdSimplex.objEquiv.symm (z 1) ∈ (Λ[n + 2, 0].obj (op ⦋1⦌)) :=
      h2 ▸ (InfinityCat.hornInitialEdge n).2
    rw [← Category.id_comp (z 1), label_comp σ₀ (z 1) h',
      show (⟨_, h'⟩ : (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌) = InfinityCat.hornInitialEdge n from
        Subtype.ext h2.symm, h₁]
    exact he
  have hle (i j : Fin (n + 3)) (hij : i ≤ j) (hi : φ.toOrderHom 0 ≠ φ.toOrderHom i)
      (hj : φ.toOrderHom 0 ≠ φ.toOrderHom j) : label σ₀ (z i) ≤ label σ₀ (z j) := by
    by_cases h1 : i = 1
    · rw [h1, hz]
      exact Fin.zero_le _
    have hi0 : i ≠ 0 := by rintro rfl; exact hi rfl
    have h1i : (1 : Fin (n + 3)) < i := by
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_zero, Fin.val_one, ne_eq] at h1 hi0 ⊢
      omega
    have key := label_le h (t i j hij) (ht i j hij 1 (by simp) h1i.ne (h1i.trans_le hij).ne)
      (SimplexCategory.mkOfLe 0 1 (by decide)) (SimplexCategory.mkOfLe 0 2 (by decide)) hi hj
      (by decide)
    convert key using 2 <;> exact SimplexCategory.Hom.ext_one_left _ _
  have hc {k : SimplexCategory} (x : k ⟶ ⦋n + 2⦌)
      (hx : stdSimplex.objEquiv.symm x ∈ (Λ[n + 2, 0].obj (op k))) (e : ⦋1⦌ ⟶ k)
      (hne : φ.toOrderHom ((e ≫ x).toOrderHom 0) ≠ φ.toOrderHom ((e ≫ x).toOrderHom 1)) :
      label σ₀ (z ((e ≫ x).toOrderHom 1)) = (σ₀.app _ ⟨_, hx⟩).1.2 e := by
    have hij : (e ≫ x).toOrderHom 0 ≤ (e ≫ x).toOrderHom 1 :=
      (e ≫ x).toOrderHom.monotone (by decide)
    obtain ⟨l, hl, hlx⟩ : ∃ l : Fin (n + 3), l ≠ 0 ∧ ∀ a, l ≠ (e ≫ x).toOrderHom a := by
      obtain ⟨l, hl, hlx⟩ := (mem_horn_iff_notMem_range _ _).1 (Λ[n + 2, 0].map e.op hx)
      exact ⟨l, hl, fun a ha => hlx ⟨a, ha.symm⟩⟩
    have h0j : φ.toOrderHom 0 ≠ φ.toOrderHom ((e ≫ x).toOrderHom 1) := by
      intro h0
      have h1 := φ.toOrderHom.monotone (Fin.zero_le ((e ≫ x).toOrderHom 0))
      exact hne (le_antisymm (φ.toOrderHom.monotone hij) (h0 ▸ h1))
    have hy := ht _ _ hij l hl (hlx 0) (hlx 1)
    let a : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.mkOfLe 0 2 (by decide)
    let b : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.mkOfLe 1 2 (by decide)
    have ha : a ≫ t _ _ hij = z ((e ≫ x).toOrderHom 1) := SimplexCategory.Hom.ext_one_left _ _
    have hb : b ≫ t _ _ hij = e ≫ x := SimplexCategory.Hom.ext_one_left _ _
    exact (((congrArg (label σ₀) ha).symm.trans
      ((label_le h (t _ _ hij) hy a b h0j hne le_rfl).antisymm
        (label_le h (t _ _ hij) hy b a hne h0j le_rfl))).trans (congrArg (label σ₀) hb)).trans
          (label_comp σ₀ x hx e)
  open Classical in
  let c (e : ⦋1⦌ ⟶ ⦋n + 2⦌) : Fin 2 :=
    if φ.toOrderHom (e.toOrderHom 0) = φ.toOrderHom (e.toOrderHom 1) then 0
    else label σ₀ (z (e.toOrderHom 1))
  have h0 (e : ⦋1⦌ ⟶ ⦋n + 2⦌) (he : φ.toOrderHom (e.toOrderHom 0) ≠ φ.toOrderHom (e.toOrderHom 1)) :
      φ.toOrderHom 0 ≠ φ.toOrderHom (e.toOrderHom 1) := fun h0 =>
    he ((φ.toOrderHom.monotone (e.toOrderHom.monotone (Fin.zero_le 1))).antisymm
      (h0 ▸ φ.toOrderHom.monotone (Fin.zero_le _)))
  refine ⟨SSet.yonedaEquiv.symm ⟨(φ, c), fun e he => if_pos he, fun e e' he he' hee => ?_⟩, ?_, ?_⟩
  · exact (if_neg he).trans_le ((hle _ _ hee (h0 e he) (h0 e' he')).trans (if_neg he').ge)
  · refine NatTrans.ext (funext fun ⟨k⟩ => ConcreteCategory.ext_apply fun ⟨x, hx⟩ => ?_)
    obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    refine Subtype.ext (Prod.ext (shape_app h x hx).symm (funext fun e => ?_))
    by_cases he : φ.toOrderHom ((e ≫ x).toOrderHom 0) = φ.toOrderHom ((e ≫ x).toOrderHom 1)
    · refine (if_pos he).trans ((σ₀.app _ ⟨_, hx⟩).2.eq_zero e ?_).symm
      rw [shape_app h x hx]
      exact he
    · exact (if_neg he).trans (hc x hx e he)
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact stdSimplex.objEquiv.symm_apply_apply _

/-- The map from the interval that labels every edge by zero. -/
def zeroSection : Δ[1] ⟶ collapsedTriangle where
  app _ := ↾fun s => ⟨(stdSimplex.objEquiv s, fun _ => 0), fun _ _ => rfl, fun _ _ _ _ _ => le_rfl⟩
  naturality _ _ _ := rfl

/-- The map from the interval is a section of the projection. -/
theorem zeroSection_proj : zeroSection ≫ proj = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.ext_apply fun s =>
    stdSimplex.objEquiv.symm_apply_apply s)

variable (i : (Δ[1] : SSet.{0}) _⦋0⦌)

/-- The fibres of the projection have one simplex in each dimension. -/
theorem subsingleton_fibre (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((InfinityCat.fibre proj i).obj n) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff i _).1 hx
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff i _).1 hy
  obtain rfl := Subsingleton.elim f g
  have h : x.1.1 = y.1.1 := stdSimplex.objEquiv.symm.injective (hf.symm.trans hg)
  have hc {z : collapsedTriangle.obj n} (hz : (Δ[1] : SSet.{0}).map f.op i = proj.app n z)
      (e : ⦋1⦌ ⟶ n.unop) : z.1.2 e = 0 := by
    refine z.2.eq_zero e ?_
    have h' : z.1.1 = f ≫ stdSimplex.objEquiv i := stdSimplex.objEquiv.symm.injective hz.symm
    rw [h']
    exact congrArg (stdSimplex.objEquiv i).toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  exact Subtype.ext (Subtype.ext (Prod.ext h (funext fun e => (hc hf e).trans (hc hg e).symm)))

/-- The fibres of the projection are points. -/
noncomputable def isTerminalFibre : IsTerminal (InfinityCat.fibre proj i : SSet.{0}) :=
  IsTerminal.ofUniqueHom (fun _ => SSet.const
    ⟨zeroSection.app _ i, (InfinityCat.vertex_mem_fibre_iff _ _ _).2
      (congrArg (fun f => f.app _ i) zeroSection_proj)⟩)
    fun _ _ => NatTrans.ext (funext fun n => ConcreteCategory.ext_apply fun _ =>
      (subsingleton_fibre i n).elim _ _)

/-- Two maps over the same vertex of the interval agree. -/
theorem hom_ext_of_const {Y : SSet.{0}} {a b : Y ⟶ collapsedTriangle}
    (ha : a ≫ proj = SSet.const i) (hb : b ≫ proj = SSet.const i) : a = b := by
  have h := (isTerminalFibre i).hom_ext
    (Subcomplex.lift a (InfinityCat.range_le_fibre _ _ _ ha))
    (Subcomplex.lift b (InfinityCat.range_le_fibre _ _ _ hb))
  simpa using congrArg (· ≫ (InfinityCat.fibre proj i).ι) h

variable {i} in
/-- Every edge of the interval has an associated functor between the fibres. -/
theorem isAssociatedFunctor {j : (Δ[1] : SSet.{0}) _⦋0⦌} (f : Edge i j) :
    InfinityCat.IsAssociatedFunctor proj f ((isTerminalFibre j).from _) := by
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ≫ zeroSection, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, zeroSection_proj, Category.comp_id]
  · exact isCoCartesianEdge rfl
  · refine hom_ext_of_const i ?_ (InfinityCat.fibre_ι_comp _ _)
    rw [Category.assoc, Category.assoc, Category.assoc, zeroSection_proj, Category.comp_id,
      InfinityCat.ι₀_snd_yonedaEquiv_symm, f.src_eq]
  · refine hom_ext_of_const j ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, zeroSection_proj, Category.comp_id,
        InfinityCat.ι₁_snd_yonedaEquiv_symm, f.tgt_eq]
    · rw [Category.assoc, InfinityCat.fibre_ι_comp, comp_const]

/-- The fibres of the projection have all small colimits. -/
theorem hasSmallColimits_fibre :
    InfinityCat.HasSmallColimits.{w} (InfinityCat.fibre proj i : SSet.{0}) := by
  have hT := isTerminalFibre i
  have := (ZeroCategory.isStableCategory_of_isTerminal hT).quasicategory
  intro K _ p
  let z : (InfinityCat.fibre proj i : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (hT.from _)
  exact ⟨SSet.yonedaEquiv ((ZeroCategory.isTerminalCoconeSpace hT p).from _),
    InfinityCat.isColimitCocone_of_eq_const_isHomInitial
      (ZeroCategory.isZeroVertex_of_isTerminal hT z).1 (hT.hom_ext _ _) _
      (ZeroCategory.simplex_eq hT _ _)⟩

/-- The fibres of the projection have the t-structure for which every object is both connective and
coconnective. -/
theorem isTStructure_fibre :
    InfinityCat.IsTStructure (InfinityCat.fibre proj i : SSet.{0}) Set.univ Set.univ := by
  have hT := isTerminalFibre i
  have h := isTStructure_zeros (ZeroCategory.isStableCategory_of_isTerminal hT)
  have hz : {v | IsZeroVertex (InfinityCat.fibre proj i : SSet.{0}) v} = Set.univ :=
    Set.eq_univ_of_forall (ZeroCategory.isZeroVertex_of_isTerminal hT)
  rwa [hz] at h

variable {i} in
/-- Every edge of the interval has an associated functor between the fibres that preserves small
colimits. -/
theorem exists_isAssociatedFunctor {j : (Δ[1] : SSet.{0}) _⦋0⦌} (f : Edge i j) :
    ∃ F, InfinityCat.IsAssociatedFunctor proj f F ∧ SSet.PreservesSmallColimits.{w} F := by
  have hT := isTerminalFibre j
  have := (ZeroCategory.isStableCategory_of_isTerminal hT).quasicategory
  let z : (InfinityCat.fibre proj j : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (hT.from _)
  refine ⟨SSet.const z, ?_, InfinityCat.preservesSmallColimits_const_of_isHomInitial
    (ZeroCategory.isZeroVertex_of_isTerminal hT z).1⟩
  rw [hT.hom_ext (SSet.const z) ((isTerminalFibre j).from _)]
  exact isAssociatedFunctor f

/-- The labels of the vertices `1`, `2` and `3` of a tetrahedron without filler. -/
def lab : Fin 4 → Fin 2 := ![0, 0, 1, 0]

/-- The tetrahedron over the interval with its vertex `0` alone over `0`. -/
def shape : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨![0, 1, 1, 1], by decide⟩

/-- The labels decrease in one face of the tetrahedron only. -/
theorem eq_of_not_lab_le : ∀ l a b : Fin 4, shape.toOrderHom l ≠ shape.toOrderHom a → a ≤ b →
    ¬ lab a ≤ lab b → l = 0 ∧ a = 2 ∧ b = 3 := by
  decide

/-- The triangle with a collapsed edge is no infinity-category. -/
theorem not_quasicategory : ¬ Quasicategory collapsedTriangle := by
  intro hQ
  let σ₀ : (Λ[3, 1] : SSet.{0}) ⟶ collapsedTriangle :=
    { app n := ↾fun x => ⟨(stdSimplex.objEquiv x.1 ≫ shape, fun e =>
          if shape.toOrderHom ((e ≫ stdSimplex.objEquiv x.1).toOrderHom 0) =
            shape.toOrderHom ((e ≫ stdSimplex.objEquiv x.1).toOrderHom 1) then 0
          else lab ((e ≫ stdSimplex.objEquiv x.1).toOrderHom 1)),
        fun e he => if_pos he, fun e e' he he' hee => by
          refine (if_neg he).trans_le (le_of_le_of_eq ?_ (if_neg he').symm)
          by_contra hab
          obtain ⟨h0, h2, h3⟩ := eq_of_not_lab_le _ _ _ he
            ((stdSimplex.objEquiv x.1).toOrderHom.monotone hee) hab
          refine x.2 (Set.eq_univ_iff_forall.2 fun j => ?_)
          fin_cases j
          exacts [.inl ⟨_, h0⟩, .inr rfl, .inl ⟨_, h2⟩, .inl ⟨_, h3⟩]⟩
      naturality _ _ _ := rfl }
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (by decide) (by decide) σ₀
  have key (e : ⦋1⦌ ⟶ ⦋3⦌) (he : stdSimplex.objEquiv.symm e ∈ Λ[3, 1].obj (op ⦋1⦌)) :
      σ₀.app _ ⟨_, he⟩ = collapsedTriangle.map e.op (SSet.yonedaEquiv σ) := by
    rw [hσ]
    change σ.app _ (stdSimplex.objEquiv.symm e) = _
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply σ]
    rfl
  have key' (j : Fin 4) (hj : shape.toOrderHom 0 ≠ shape.toOrderHom j) :
      (SSet.yonedaEquiv σ).1.1.toOrderHom 0 ≠ (SSet.yonedaEquiv σ).1.1.toOrderHom j ∧
        (SSet.yonedaEquiv σ).1.2 (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)) = lab j := by
    have h := key (SimplexCategory.mkOfLe 0 j (Fin.zero_le j))
      (by rw [horn_obj_eq_univ _ _ (by decide)]; trivial)
    have h1 (a : Fin 2) := congrArg (fun s => s.1.1.toOrderHom a) h
    have h2 := congrArg (fun s => s.1.2 (𝟙 _)) h
    refine ⟨fun h' => hj ((h1 0).trans (h'.trans (h1 1).symm)), ?_⟩
    exact (congrArg (SSet.yonedaEquiv σ).1.2 (Category.id_comp _)).symm.trans
      (h2.symm.trans (if_neg hj))
  have h := (SSet.yonedaEquiv σ).2.mono (SimplexCategory.mkOfLe 0 2 (Fin.zero_le 2))
    (SimplexCategory.mkOfLe 0 3 (Fin.zero_le 3)) (key' 2 (by decide)).1 (key' 3 (by decide)).1
    (by decide)
  rw [(key' 2 (by decide)).2, (key' 3 (by decide)).2] at h
  exact absurd h (by decide)

end ComplementaryLemmas.CollapsedTriangle
