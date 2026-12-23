import Canon.AlgebraicTopology.Quasicategory.RightFibration
import Canon.AlgebraicTopology.Quasicategory.Model.Covariant

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet.RightFibrationSanity

/-- The vertices of `Δ¹`. -/
abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The vertex of `Δ⁰`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

lemma v_ne : v.{u} 0 ≠ v 1 := fun h => by
  have h' := congrArg stdSimplex.obj₀Equiv h
  simp only [v, Equiv.apply_symm_apply] at h'
  exact absurd h' (by decide)

lemma const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext i; fin_cases i; rfl]
  simp only [op_id, Functor.map_id_apply]

lemma hom_ext_stdSimplexOne {K : SSet.{u}} {f g : K ⟶ Δ[1]}
    (h : ∀ n x j, (stdSimplex.objEquiv (f.app n x)).toOrderHom j =
      (stdSimplex.objEquiv (g.app n x)).toOrderHom j) : f = g := by
  ext n x
  apply stdSimplex.objEquiv.injective
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (h n x)))

lemma objEquiv_app_apply {K : SSet.{u}} (f : K ⟶ Δ[1]) {n : ℕ} (x : K _⦋n⦌)
    (j : Fin (n + 1)) :
    (stdSimplex.objEquiv (f.app _ x)).toOrderHom j = (stdSimplex.objEquiv
      (f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x))).toOrderHom 0 := by
  rw [NatTrans.naturality_apply]
  rfl

/-- Two maps into `Δ¹` agreeing on vertices are equal. -/
lemma hom_ext_vertex {K : SSet.{u}} {f g : K ⟶ Δ[1]}
    (h : ∀ x : K _⦋0⦌, f.app _ x = g.app _ x) : f = g :=
  hom_ext_stdSimplexOne fun n x j => by
    induction n using Opposite.rec with | _ n =>
    obtain ⟨n⟩ := n
    rw [objEquiv_app_apply f x j, objEquiv_app_apply g x j, h]

/-- `{0} ⊂ Δ¹` is a right fibration. -/
lemma isRightFibration_const_zero :
    IsRightFibration (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro n i hi
  refine ⟨fun {t b} sq =>
    ⟨⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩⟩⟩
  rw [comp_const]
  have hk (j : Fin (n + 2)) : stdSimplex.obj₀Equiv (b.app _ (stdSimplex.obj₀Equiv.symm j)) =
      (stdSimplex.objEquiv (yonedaEquiv b)).toOrderHom j := by
    have h := yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv b)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j)
    rw [Equiv.symm_apply_apply] at h
    exact (congrArg stdSimplex.obj₀Equiv h).trans rfl
  have hx : (stdSimplex.obj₀Equiv.symm (Fin.last _) : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
      (horn.{u} (n + 1) i).obj _ :=
    (mem_horn_iff_notMem_range _ i).2 ⟨0, ne_of_lt hi, fun ⟨z, hz⟩ => by
      have : (Fin.last _ : Fin (n + 2)) = 0 := hz
      exact absurd this Fin.last_pos.ne'⟩
  have h0 := congrArg (fun φ => φ.app _ ⟨_, hx⟩) sq.w
  change (const (v 0)).app _ (t.app _ ⟨_, hx⟩) =
    b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last _)) at h0
  rw [const_app_vertex] at h0
  have h1 := hk (Fin.last _)
  rw [← h0] at h1
  refine hom_ext_vertex fun x => ?_
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  rw [const_app_vertex]
  apply stdSimplex.obj₀Equiv.injective
  rw [hk]
  have hm := (stdSimplex.objEquiv (yonedaEquiv b)).toOrderHom.monotone (Fin.le_last j)
  rw [← h1] at hm
  exact le_antisymm (Fin.zero_le _) hm

/-- `{1} ⊂ Δ¹` is a left fibration. -/
lemma isLeftFibration_const_one :
    IsLeftFibration (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro n i hi
  refine ⟨fun {t b} sq =>
    ⟨⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩⟩⟩
  rw [comp_const]
  have hk (j : Fin (n + 2)) : stdSimplex.obj₀Equiv (b.app _ (stdSimplex.obj₀Equiv.symm j)) =
      (stdSimplex.objEquiv (yonedaEquiv b)).toOrderHom j := by
    have h := yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv b)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j)
    rw [Equiv.symm_apply_apply] at h
    exact (congrArg stdSimplex.obj₀Equiv h).trans rfl
  have hx : (stdSimplex.obj₀Equiv.symm 0 : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
      (horn.{u} (n + 1) i).obj _ :=
    (mem_horn_iff_notMem_range _ i).2 ⟨Fin.last _, (ne_of_lt hi).symm, fun ⟨z, hz⟩ => by
      have : (0 : Fin (n + 2)) = Fin.last _ := hz
      exact absurd this (Fin.last_pos.ne)⟩
  have h0 := congrArg (fun φ => φ.app _ ⟨_, hx⟩) sq.w
  change (const (v 1)).app _ (t.app _ ⟨_, hx⟩) = b.app _ (stdSimplex.obj₀Equiv.symm 0) at h0
  rw [const_app_vertex] at h0
  have h1 := hk 0
  rw [← h0] at h1
  refine hom_ext_vertex fun x => ?_
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  rw [const_app_vertex]
  apply stdSimplex.obj₀Equiv.injective
  rw [hk]
  have hm := (stdSimplex.objEquiv (yonedaEquiv b)).toOrderHom.monotone (Fin.zero_le j)
  rw [← h1] at hm
  exact le_antisymm hm (Fin.le_last _)

/-- Identities are right fibrations. -/
lemma isRightFibration_id (X : SSet.{u}) : IsRightFibration (𝟙 X) :=
  fun _ _ _ => ⟨fun {_ b} sq => ⟨⟨⟨b, by simpa only [Category.comp_id] using sq.w.symm,
    by simp only [Category.comp_id]⟩⟩⟩⟩

/-- `Δ⁰ ⟶ Δ⁰` lifts against everything. -/
lemma hasLiftingProperty_const_pt (x : (Δ[0] : SSet.{u}) _⦋0⦌) {X Y : SSet.{u}} (q : X ⟶ Y) :
    HasLiftingProperty (const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) q := by
  have e : (const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := stdSimplex.ext₀
  exact ⟨fun {f _} sq => ⟨⟨⟨f, by rw [e, Category.id_comp], by rw [sq.w, e, Category.id_comp]⟩⟩⟩⟩

/-- The fibre product of `{0}` and `{1}` over `Δ¹` has no vertices. -/
lemma isEmpty_pullback_const :
    IsEmpty ((pullback (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌) := by
  refine ⟨fun x => v_ne ?_⟩
  have h := congrArg (fun φ => φ.app _ x) (pullback.condition (f := (const (v.{u} 0) :
    (Δ[0] : SSet.{u}) ⟶ Δ[1])) (g := (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])))
  simpa only [comp_const, const_app_vertex] using h

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- The empty simplicial set is a Kan complex: every horn has a face, so no horn maps to it. -/
instance kanComplex_emptySSet : KanComplex emptySSet.{u} :=
  KanComplex.iff.2 fun _ i f _ ↦
    PEmpty.elim ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.obj₀Equiv.symm 0))

/-- The map out of a simplicial set without vertices. -/
def fromVertexless {X : SSet.{u}} (hX : IsEmpty (X _⦋0⦌)) (Y : SSet.{u}) : X ⟶ Y where
  app n := ↾fun x ↦ (hX.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim
  naturality m _ _ := by
    ext x; exact (hX.false (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)).elim

lemma hom_ext_of_isEmpty {X Y : SSet.{u}} (hX : IsEmpty (X _⦋0⦌)) (f g : X ⟶ Y) : f = g := by
  ext n x; exact (hX.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim

/-- A map from a simplicial set without vertices to one with a vertex is not a weak
equivalence. -/
lemma not_isWeakEquivalence_of_isEmpty {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsEmpty (X _⦋0⦌))
    (y : Y _⦋0⦌) : ¬ IsWeakEquivalence f := by
  intro h
  obtain ⟨k, -⟩ := (h emptySSet).1 (fromVertexless hX _)
  exact PEmpty.elim (k.app _ y)

/-- `{0} ⊂ Δ¹` as a right fibrant object over `Δ¹`. -/
abbrev vertexZero : RightFibrantOver Δ[1] :=
  ⟨Over.mk (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]), isRightFibration_const_zero⟩

/-- `𝟙 Δ¹` as a right fibrant object over `Δ¹`. -/
abbrev terminalOverOne : RightFibrantOver Δ[1] := ⟨Over.mk (𝟙 Δ[1]), isRightFibration_id _⟩

/-- Test (one direction of Proposition 3.5.5): a Kan complex is right fibrant over `Δ⁰`.
Catalogue: ht-def-right-fibrant-objects-over-c-and-the-category-p-c. -/
theorem rightFibrantObjects_point_of_kanComplex (X : SSet.{u}) [KanComplex X] (p : X ⟶ Δ[0]) :
    rightFibrantObjects Δ[0] (Over.mk p) := by
  change IsRightFibration p
  intro n i _
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling t
  exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- `{0} ⊂ Δ¹` is right fibrant over `Δ¹` (it is not a Kan fibration).
Catalogue: ht-def-right-fibrant-objects-over-c-and-the-category-p-c. -/
theorem rightFibrantObjects_vertexZero :
    rightFibrantObjects Δ[1] (Over.mk (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
  isRightFibration_const_zero

/-- Non-instance: `{1} = Λ[1, 1] ⊂ Δ¹` is not right fibrant over `Δ¹` (it is left fibrant).
Catalogue: ht-def-right-fibrant-objects-over-c-and-the-category-p-c. -/
theorem not_rightFibrantObjects_hornι_one_one :
    ¬ rightFibrantObjects Δ[1] (Over.mk (horn.{u} 1 1).ι) := by
  intro h
  have sq : CommSq (𝟙 _) (horn.{u} 1 1).ι (horn.{u} 1 1).ι (𝟙 _) :=
    ⟨by simp only [Fin.isValue, Category.id_comp, Category.comp_id]⟩
  obtain ⟨⟨l⟩⟩ := (h 0 1 (by decide)).sq_hasLift sq
  have hy : (l.l ≫ Λ[1, 1].ι).app _ ((stdSimplex.objEquiv.{u} (m := op ⦋1⦌)).symm (𝟙 ⦋1⦌)) ∈
      Λ[1, 1].obj (op ⦋1⦌) := (l.l.app _ _).2
  have hf : l.l ≫ Λ[1, 1].ι = 𝟙 _ := l.fac_right
  rw [hf] at hy
  exact objEquiv_symm_notMem_horn_of_isIso 1 (𝟙 ⦋1⦌) hy

lemma isWeakEquivalence_id (X : SSet.{u}) : IsWeakEquivalence (𝟙 X) := fun _ _ =>
  ⟨fun g => ⟨g, by rw [Category.id_comp]; exact Relation.EqvGen.refl _⟩,
    fun h h' hh => by simpa only [Category.id_comp] using hh⟩

/-- The identity of a right fibrant object is a fibrewise equivalence.
Catalogue: ht-def-fibrewise-equivalence. -/
theorem isFibrewiseEquivalence_id {C : SSet.{u}} (F : RightFibrantOver C) :
    IsRightFibrewiseEquivalence (𝟙 F) := by
  intro c
  have e : overFiberMap (𝟙 F : F ⟶ F).hom c = 𝟙 _ := by
    unfold overFiberMap; apply pullback.hom_ext <;>
      simp only [ObjectProperty.FullSubcategory.id_hom, Over.id_left, pullback.map_id,
        Category.id_comp]
  rw [e]
  exact isWeakEquivalence_id _

/-- Non-instance: `{0} ⊂ Δ¹` over `Δ¹` is a weak equivalence of total spaces and an isomorphism
on the fibre over `0`, but not a fibrewise equivalence: its fibre over `1` is `∅ → Δ⁰`.
Catalogue: ht-def-fibrewise-equivalence. -/
theorem not_isFibrewiseEquivalence_vertexZero :
    ¬ IsRightFibrewiseEquivalence (ObjectProperty.homMk (Over.homMk (const (v.{u} 0)) :
      vertexZero.obj ⟶ terminalOverOne.obj) : vertexZero.{u} ⟶ terminalOverOne) := by
  intro h
  refine not_isWeakEquivalence_of_isEmpty _ isEmpty_pullback_const
    ((pullback.lift (const (v 1)) (𝟙 Δ[0])
      (by simp only [Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, Category.comp_id,
        Category.id_comp]) :
      Δ[0] ⟶ pullback (𝟙 Δ[1]) (const (v.{u} 1))).app _ pt) (h (v 1))

/-- Agreement: a right fibrewise equivalence is a fibrewise equivalence
`SSet.IsFibrewiseEquivalence` (Quasicategory.Model.Covariant) of the underlying map over `C`.
Catalogue: ht-def-fibrewise-equivalence. -/
theorem isRightFibrewiseEquivalence_iff_isFibrewiseEquivalence {C : SSet.{u}}
    {F G : RightFibrantOver C} (f : F ⟶ G) :
    IsRightFibrewiseEquivalence f ↔ IsFibrewiseEquivalence f.hom :=
  Iff.rfl

/-- A vertex of `X` gives a vertex of the pairing `⟨E, (A, 1_A)⟩ = X ×_A A`.
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
theorem nonempty_pairing_terminal {A : SSet.{u}} (E : Over A) (x : E.left _⦋0⦌) :
    Nonempty (((pairing A).obj (E, Over.mk (𝟙 A))) _⦋0⦌) :=
  ⟨(pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm x ≫ E.hom)
    (by simp only [yonedaEquiv_symm_zero, const_comp, Over.mk_left, Over.mk_hom,
      Category.comp_id]) :
    Δ[0] ⟶ (pairing A).obj (E, Over.mk (𝟙 A))).app _ pt⟩

/-- The pairing of `{0}` and `{1}` over `Δ¹` is empty (the product `Δ⁰ × Δ⁰` is not).
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
theorem isEmpty_pairing_vertices :
    IsEmpty (((pairing Δ[1]).obj (Over.mk (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]),
      Over.mk (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) _⦋0⦌) :=
  isEmpty_pullback_const

/-- `{1} ⊂ Δ¹` is left fibrant over `Δ¹`.
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
theorem leftFibrantObjects_vertexOne :
    leftFibrantObjects Δ[1] (Over.mk (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
  isLeftFibration_const_one

/-- Agreement: `leftFibrantObjects` is `SSet.leftFibrantOver` (Quasicategory.Model.Covariant).
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
theorem leftFibrantObjects_eq_leftFibrantOver (C : SSet.{u}) :
    leftFibrantObjects C = leftFibrantOver C :=
  rfl

/-- The contravariant replacement `{0} = Δ¹/0 ⊂ Δ¹` of the vertex `0` of `Δ¹` (the slice of `Δ¹`
over `0`): a right fibration whose vertex inclusion `Δ⁰ → Δ⁰` is an identity.
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
noncomputable def vertexReplacement_vertexZero :
    VertexReplacement (fun _ _ p ↦ IsRightFibration p) (v.{u} 0) :=
  ⟨Over.mk (const (v 0)), isRightFibration_const_zero, pt, const_app_vertex _ _,
    fun _ _ q _ => hasLiftingProperty_const_pt pt q⟩

/-- The covariant replacement `{1} = 1\Δ¹ ⊂ Δ¹` of the vertex `1` of `Δ¹`.
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
noncomputable def vertexReplacement_vertexOne :
    VertexReplacement (fun _ _ p ↦ IsLeftFibration p) (v.{u} 1) :=
  ⟨Over.mk (const (v 1)), isLeftFibration_const_one, pt, const_app_vertex _ _,
    fun _ _ q _ => hasLiftingProperty_const_pt pt q⟩

/-- Over `Δ⁰`, with the trivial replacement, a vertex of a left fibration gives a vertex of its
derived fibre.
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
theorem nonempty_derivedFiberOver_point (F : LeftFibrantOver Δ[0]) (y : F.obj.left _⦋0⦌) :
    Nonempty ((derivedFiberOver (a := pt.{u}) ⟨Over.mk (𝟙 Δ[0]), isRightFibration_id _, pt, rfl,
      fun _ _ q _ => hasLiftingProperty_const_pt pt q⟩ F) _⦋0⦌) :=
  ⟨(pullback.lift (𝟙 Δ[0]) (yonedaEquiv.symm y) stdSimplex.ext₀ :
    Δ[0] ⟶ pullback (Over.mk (𝟙 Δ[0])).hom F.obj.hom).app _ pt⟩

/-- Non-instance: `(Δ¹, 0)` is not a contravariant replacement of `0 : Δ⁰ → Δ¹`, since `{0} ⊂ Δ¹`
is not right anodyne (it does not lift against the right fibration `{0} ⊂ Δ¹`).
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
theorem not_vertexReplacement_id :
    ¬ ∃ R : VertexReplacement (fun _ _ p ↦ IsRightFibration p) (v.{u} 0),
      R.obj = Over.mk (𝟙 Δ[1]) := by
  rintro ⟨⟨obj, -, x, hx, an⟩, rfl⟩
  change x = v 0 at hx
  subst hx
  have sq : CommSq (𝟙 Δ[0]) (const (v 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (v 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (𝟙 Δ[1]) :=
    ⟨by simp only [Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, Category.id_comp,
      Category.comp_id]⟩
  obtain ⟨⟨l⟩⟩ := (an _ isRightFibration_const_zero).sq_hasLift sq
  have h1 := congrArg (fun φ => φ.app _ (v 1)) l.fac_right
  simp only [comp_const, const_app_vertex] at h1
  exact v_ne h1

/-- `F/0` for `F = {1} ⊂ Δ¹`, computed with the replacement `{0} ⊂ Δ¹`, is empty.
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
theorem isEmpty_derivedFiberOver_vertexOne :
    IsEmpty ((derivedFiberOver vertexReplacement_vertexZero.{u}
      ⟨Over.mk (const (v 1)), isLeftFibration_const_one⟩) _⦋0⦌) :=
  isEmpty_pullback_const

/-- `E^{1/}` for `E = {0} ⊂ Δ¹`, computed with the replacement `{1} ⊂ Δ¹`, is empty.
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
theorem isEmpty_derivedFiberUnder_vertexZero :
    IsEmpty ((derivedFiberUnder vertexZero vertexReplacement_vertexOne.{u}) _⦋0⦌) :=
  isEmpty_pullback_const

/-- A map `F → G` over `C` is a vertex of `Map_C(F, G)`.
Catalogue: ht-con-the-relative-mapping-space-map-c-f-g. -/
theorem nonempty_relativeMappingSpace {C : SSet.{u}} {F G : Over C} (f : F ⟶ G) :
    Nonempty ((relativeMappingSpaceOver F G) _⦋0⦌) :=
  ⟨(pullback.lift (toUnit Δ[0] ≫ curry (fst F.left (𝟙_ _) ≫ f.left)) (toUnit Δ[0])
    (by rw [Category.assoc, ← curry_natural_right, Category.assoc, Over.w]) :
      Δ[0] ⟶ relativeMappingSpaceOver F G).app _ pt⟩

/-- `Map_{Δ¹}(h(1), {0}) ≃ {0}_1` is empty (`Hom(Δ⁰, Δ⁰)` is not).
Catalogue: ht-con-the-relative-mapping-space-map-c-f-g. -/
theorem isEmpty_relativeMappingSpace_vertex :
    IsEmpty ((relativeMappingSpaceOver (Over.mk (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
      (Over.mk (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) _⦋0⦌) := by
  refine ⟨fun x => v_ne ?_⟩
  let y : Δ[0] ⟶ pullback ((ihom Δ[0]).map (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
      (curry (fst Δ[0] (𝟙_ _) ≫ (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) :=
    yonedaEquiv.symm x
  have h : uncurry ((y ≫ pullback.fst _ _) ≫
      (ihom Δ[0]).map (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) =
      uncurry ((y ≫ pullback.snd _ _) ≫
        curry (fst Δ[0] (𝟙_ _) ≫ (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  rw [uncurry_natural_right, uncurry_natural_left (y ≫ pullback.snd _ _), uncurry_curry] at h
  simp only [comp_const] at h
  have h2 := congrArg (fun φ => φ.app (op ⦋0⦌) ((lift (𝟙 Δ[0]) (𝟙 Δ[0]) :
    (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[0]).app _ pt)) h
  simp only [const_app_vertex] at h2
  exact h2

/-- Restriction along the identity is the identity.
Catalogue: ht-con-the-relative-mapping-space-map-c-f-g. -/
theorem relativeMappingSpaceOver.precomp_id {C : SSet.{u}} (F G : Over C) :
    relativeMappingSpaceOver.precomp (𝟙 F) G = 𝟙 _ := by
  unfold relativeMappingSpaceOver.precomp relativeMappingSpaceOver
  apply pullback.hom_ext <;>
    simp only [Over.id_left, pre_id, NatTrans.id_app, pullback.map_id, Category.id_comp]

/-- For `X = {0} ⊂ Δ¹` and `u = 1_{Δ¹}`, a section exists: `Map(h_1, X) ≃ X_1` is empty.
Catalogue: ht-con-restriction-maps-on-the-derived-fibre-of-a-right-fibration-a. -/
theorem nonempty_restrictionSection_vertexZero :
    Nonempty (RestrictionSection vertexZero.{u} (𝟙 Δ[1])) := by
  have hE : IsEmpty ((relativeMappingSpaceOver (Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1]))
      vertexZero.{u}.obj) _⦋0⦌) := by
    rw [Category.comp_id, stdSimplex.δ_zero_eq_const]
    exact isEmpty_relativeMappingSpace_vertex
  exact ⟨⟨fromVertexless hE _, hom_ext_of_isEmpty hE _ _⟩⟩

/-- The restriction to the target vertex has a section, hence is an epimorphism.
Catalogue: ht-con-restriction-maps-on-the-derived-fibre-of-a-right-fibration-a. -/
theorem epi_of_restrictionSection {A : SSet.{u}} {X : RightFibrantOver A} {u : Δ[1] ⟶ A}
    (s : RestrictionSection X u) : Epi (relativeMappingSpaceOver.precomp
      (Over.homMk (stdSimplex.δ 0) : Over.mk (stdSimplex.δ 0 ≫ u) ⟶ Over.mk u) X.obj) :=
  haveI : IsSplitEpi (relativeMappingSpaceOver.precomp
      (Over.homMk (stdSimplex.δ 0) : Over.mk (stdSimplex.δ 0 ≫ u) ⟶ Over.mk u) X.obj) :=
    ⟨⟨⟨s.sec, s.sec_comp⟩⟩⟩
  inferInstance

/-- The comparison is a monomorphism when the top edge of (4.4.35.2) is.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
theorem mono_comparison {A B : SSet.{u}} {p : A ⟶ B} {v' : Δ[1] ⟶ B}
    (D : CosliceComparisonData p v') [Mono D.map] : Mono D.comparison :=
  ⟨fun g h e => by
    have e1 := congrArg (· ≫ pullback.fst _ _) e
    have e2 := congrArg (· ≫ pullback.snd _ _) e
    simp only [CosliceComparisonData.comparison, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_snd, Category.comp_id] at e1 e2
    exact pullback.hom_ext e1 ((cancel_mono D.map).1 (by simpa only [Category.assoc] using e2))⟩

/-- For `p = {0} ⊂ Δ¹` and `v = 1_{Δ¹}`, `A_{b₁} = ∅`, so the source of the comparison is empty.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
theorem isEmpty_comparison_source
    (D : CosliceComparisonData (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (𝟙 Δ[1])) :
    IsEmpty ((pullback (targetFiberι _ _) D.src.hom) _⦋0⦌) := by
  refine ⟨fun x => v_ne ?_⟩
  let w := (pullback.fst (targetFiberι _ _) D.src.hom).app _ x
  have h1 := congrArg (fun φ => φ.app _ w) (pullback.condition
    (f := pullback.fst (𝟙 Δ[1]) (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
    (g := (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])))
  have h2 := congrArg (fun φ => φ.app _ ((pullback.fst _ _ : fiber (pullback.fst (𝟙 Δ[1])
    (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) (v 1) ⟶ _).app _ w)) (pullback.condition
    (f := 𝟙 Δ[1]) (g := (const (v.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])))
  simp only [comp_const, const_app_vertex, NatTrans.comp_app, NatTrans.id_app] at h1 h2
  exact h2.symm.trans (by simpa only [Fin.isValue, Category.comp_id,
    stdSimplex.obj₀Equiv_symm_apply, comp_apply] using h1)

/-- Non-instance: `{0} = Λ[1, 0] ⊂ Δ¹` is not left fibrant over `Δ¹` (it is right fibrant).
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
theorem not_leftFibrantObjects_hornι_one_zero :
    ¬ leftFibrantObjects Δ[1] (Over.mk (horn.{u} 1 0).ι) := by
  intro h
  have sq : CommSq (𝟙 _) (horn.{u} 1 0).ι (horn.{u} 1 0).ι (𝟙 _) :=
    ⟨by simp only [Fin.isValue, Category.id_comp, Category.comp_id]⟩
  obtain ⟨⟨l⟩⟩ := (h 0 0 (by decide)).sq_hasLift sq
  have hy : (l.l ≫ Λ[1, 0].ι).app _ ((stdSimplex.objEquiv.{u} (m := op ⦋1⦌)).symm (𝟙 ⦋1⦌)) ∈
      Λ[1, 0].obj (op ⦋1⦌) := (l.l.app _ _).2
  have hf : l.l ≫ Λ[1, 0].ι = 𝟙 _ := l.fac_right
  rw [hf] at hy
  exact objEquiv_symm_notMem_horn_of_isIso 0 (𝟙 ⦋1⦌) hy

/-- `R⟨h_A, F⟩ ≃ F` in `ho(sSet)`: pairing with the terminal right fibration `1_A` is, up to
isomorphism, the total space of `F` (the fibre product `A ×_A Y`; a product is not).
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
theorem nonempty_derivedPairing_terminal_iso {A : SSet.{u}} (F : LeftFibrantOver A) :
    Nonempty ((derivedPairing A).obj (⟨Over.mk (𝟙 A), isRightFibration_id A⟩, F) ≅
      toClassicalHomotopyCategory.obj F.obj.left) := by
  have : IsIso (pullback.snd (𝟙 A) F.obj.hom) := pullback_snd_iso_of_left_iso _ _
  let e : pullback (𝟙 A) F.obj.hom ≅ F.obj.left := asIso (pullback.snd (𝟙 A) F.obj.hom)
  exact ⟨toClassicalHomotopyCategory.mapIso e⟩

section MappingSpace

variable {C : SSet.{u}}

/-- The projection `Map_C(F, G) → Hom(F, G)`. -/
noncomputable def π₁ (F G : Over C) : relativeMappingSpaceOver F G ⟶ (ihom F.left).obj G.left :=
  pullback.fst ((ihom F.left).map G.hom) (curry (fst F.left (𝟙_ _) ≫ F.hom))

lemma π₁_condition (F G : Over C) : π₁ F G ≫ (ihom F.left).map G.hom =
    toUnit _ ≫ curry (fst F.left (𝟙_ _) ≫ F.hom) := by
  have h := pullback.condition (f := (ihom F.left).map G.hom)
    (g := curry (fst F.left (𝟙_ _) ≫ F.hom))
  rw [toUnit_unique (pullback.snd _ _) (toUnit _)] at h
  exact h

/-- The evaluation `F × Map_C(F, G) → G`. -/
noncomputable def ev (F G : Over C) : F.left ⊗ relativeMappingSpaceOver F G ⟶ G.left :=
  uncurry (π₁ F G)

lemma ev_hom (F G : Over C) : ev F G ≫ G.hom = fst _ _ ≫ F.hom := by
  rw [ev, ← uncurry_natural_right, π₁_condition, uncurry_natural_left, uncurry_curry]
  simp only [whiskerLeft_fst_assoc]

/-- A map `F × T → G` over `C` as a map `T → Map_C(F, G)`. -/
noncomputable def mk {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : T ⟶ relativeMappingSpaceOver F G :=
  pullback.lift (curry g) (toUnit T) (by
    rw [← curry_natural_right, hg, ← curry_natural_left]
    simp only [whiskerLeft_fst_assoc])

lemma mk_π₁ {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : mk g hg ≫ π₁ F G = curry g :=
  pullback.lift_fst _ _ _

lemma whiskerLeft_mk_ev {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : (F.left ◁ mk g hg) ≫ ev F G = g := by
  rw [ev, ← uncurry_natural_left, mk_π₁, uncurry_curry]

lemma hom_ext_ev {F G : Over C} {T : SSet.{u}} {φ ψ : T ⟶ relativeMappingSpaceOver F G}
    (h : (F.left ◁ φ) ≫ ev F G = (F.left ◁ ψ) ≫ ev F G) : φ = ψ := by
  refine pullback.hom_ext (f := (ihom F.left).map G.hom)
    (g := curry (fst F.left (𝟙_ _) ≫ F.hom)) ?_ (toUnit_unique _ _)
  apply uncurry_injective
  change uncurry (φ ≫ π₁ F G) = uncurry (ψ ≫ π₁ F G)
  rw [uncurry_natural_left, uncurry_natural_left]
  exact h

lemma precomp_π₁ {F F' : Over C} (i : F' ⟶ F) (G : Over C) :
    relativeMappingSpaceOver.precomp i G ≫ π₁ F' G = π₁ F G ≫ (pre i.left).app G.left :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma precomp_ev {F F' : Over C} (i : F' ⟶ F) (G : Over C) :
    (F'.left ◁ relativeMappingSpaceOver.precomp i G) ≫ ev F' G = (i.left ▷ _) ≫ ev F G := by
  rw [ev, ev, ← uncurry_natural_left, precomp_π₁, uncurry_pre_app]

end MappingSpace

/-- The constant simplicial set `K(S)` (the discrete ∞-groupoid on `S`). -/
abbrev discrete (S : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- A map from a standard simplex to a constant simplicial set is constant. -/
theorem app_eq_yonedaEquiv {S : Type u} {m : ℕ} (g : Δ[m] ⟶ discrete S)
    (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k) : g.app k y = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

/-- A constant simplicial set is a Kan complex. -/
theorem kanComplex_discrete (S : Type u) : KanComplex (discrete S) := by
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk ↦ by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (SSet.yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [app_eq_yonedaEquiv, app_eq_yonedaEquiv] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    simp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  let x : S := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨(SSet.yonedaEquiv (X := discrete S) (n := ⦋n + 1⦌)).symm x, fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← app_eq_yonedaEquiv (stdSimplex.δ j ≫ _) (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, app_eq_yonedaEquiv, Equiv.apply_symm_apply, key]

/-- The projection `K(S) × B → B` is a right fibration (fill the `K(S)` component, a
Kan complex, and keep the `B` component). -/
theorem isRightFibration_snd (S : Type u) (B : SSet.{u}) :
    IsRightFibration (snd (discrete S) B) := by
  intro n i _
  refine ⟨fun {σ τ} sq => ?_⟩
  have := kanComplex_discrete S
  obtain ⟨ρ, hρ⟩ := KanComplex.hornFilling (σ ≫ fst _ _)
  exact ⟨⟨{ l := lift ρ τ
            fac_left := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, lift_fst, hρ]
              · rw [Category.assoc, lift_snd, sq.w]
            fac_right := lift_snd _ _ }⟩⟩

/-- The trivial bundle `K(Bool) × Δ¹ → Δ¹` as a right fibrant object over `Δ¹`. -/
abbrev boolBundle : RightFibrantOver Δ[1] :=
  ⟨Over.mk (snd (discrete.{u} (ULift Bool)) Δ[1]), isRightFibration_snd _ _⟩

/-- The collapse `Δ¹ → Δ⁰`. -/
noncomputable abbrev collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The section of `Map_{Δ¹}((Δ¹, 1), X) → Map_{Δ¹}(h_1, X) ≃ X_1` for the trivial bundle
`X = K(Bool) × Δ¹ → Δ¹` and the edge `0 → 1`: a map `h_1 × T → X` over `Δ¹` is extended to
`Δ¹ × T → X` over `Δ¹`, constantly in the fibre `K(Bool)`.
Catalogue: ht-con-restriction-maps-on-the-derived-fibre-of-a-right-fibration-a. -/
noncomputable def restrictionSection_boolBundle :
    RestrictionSection boolBundle.{u} (𝟙 Δ[1]) where
  sec := mk (F := Over.mk (𝟙 Δ[1]))
    (lift ((collapse ▷ _) ≫ ev (Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1])) boolBundle.obj ≫ fst _ _)
      (fst _ _)) (by simp only [Over.mk_left, Nat.reduceAdd, Fin.isValue, Over.mk_hom,
      lift_snd, Category.comp_id])
  sec_comp := by
    apply hom_ext_ev
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, precomp_ev]
    simp only [Over.homMk_left, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [whisker_exchange_assoc, whiskerLeft_mk_ev]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← comp_whiskerRight_assoc,
        show stdSimplex.δ 0 ≫ collapse.{u} = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
      simp only [Nat.reduceAdd, Fin.isValue, Over.mk_left, id_whiskerRight, Category.id_comp]
    · rw [Category.assoc, lift_snd]
      have := ev_hom (Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1])) boolBundle.{u}.obj
      simp only [Over.mk_hom, Category.comp_id] at this
      simp only [this]
      simp only [Nat.reduceAdd, Fin.isValue, Over.mk_left, whiskerRight_fst]

/-- Non-degenerate existence: the trivial right fibration `K(Bool) × Δ¹ → Δ¹` has a section of
the restriction `Map_{Δ¹}((Δ¹, 1), X) → Map_{Δ¹}(h_1, X)` over the edge `0 → 1` (its fibres are
non-empty, unlike `nonempty_restrictionSection_vertexZero`).
Catalogue: ht-con-restriction-maps-on-the-derived-fibre-of-a-right-fibration-a. -/
theorem nonempty_restrictionSection_boolBundle :
    Nonempty (RestrictionSection boolBundle.{u} (𝟙 Δ[1])) :=
  ⟨restrictionSection_boolBundle⟩

lemma comp_discrete_δ {S : Type u} (g : Δ[1] ⟶ discrete S) :
    stdSimplex.δ 0 ≫ g = stdSimplex.δ 1 ≫ g := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_comp, app_eq_yonedaEquiv, app_eq_yonedaEquiv]

lemma whiskerRight_δ_eq (i : Fin 2) :
    (stdSimplex.δ i ▷ (Δ[0] : SSet.{u})) = fst _ _ ≫ stdSimplex.δ i ≫
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Nat.reduceAdd, whiskerRight_fst, comp_lift, Category.comp_id,
      IsTerminal.comp_from, IsTerminal.from_self, lift_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For `X = K(Bool) × Δ¹ → Δ¹`, the edge `0 → 1` and ANY section, `u^* : X_1 → X_0` keeps the
`K(Bool)` coordinate of a vertex: a section is constant in the discrete fibre.
Catalogue: ht-con-restriction-maps-on-the-derived-fibre-of-a-right-fibration-a. -/
theorem restrictionSection_map_fst (s : RestrictionSection boolBundle.{u} (𝟙 Δ[1]))
    (M : Δ[0] ⟶ relativeMappingSpaceOver (Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1])) boolBundle.obj) :
    (Δ[0] ◁ (M ≫ s.map)) ≫ ev (Over.mk (stdSimplex.δ 1 ≫ 𝟙 Δ[1])) boolBundle.obj ≫ fst _ _ =
      (Δ[0] ◁ M) ≫ ev (Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1])) boolBundle.obj ≫ fst _ _ := by
  have hM : M = M ≫ s.sec ≫ relativeMappingSpaceOver.precomp
      (Over.homMk (stdSimplex.δ 0) : Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1]) ⟶ Over.mk (𝟙 Δ[1]))
      boolBundle.obj := by rw [s.sec_comp, Category.comp_id M]
  have e1 := precomp_ev (Over.homMk (stdSimplex.δ 1) :
    Over.mk (stdSimplex.δ 1 ≫ 𝟙 Δ[1]) ⟶ Over.mk (𝟙 Δ[1])) boolBundle.obj
  have e0 := precomp_ev (Over.homMk (stdSimplex.δ 0) :
    Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1]) ⟶ Over.mk (𝟙 Δ[1])) boolBundle.obj
  simp only [Over.mk_left, Over.homMk_left] at e0 e1
  conv_rhs => rw [hM]
  simp only [RestrictionSection.map, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e0]
  simp only [whisker_exchange_assoc, whiskerRight_δ_eq, Category.assoc]
  rw [comp_discrete_δ]

/-- An `m`-simplex of `Δ¹` is determined by its vertices. -/
lemma stdSimplexOne_ext {m : ℕ} {x y : (Δ[1] : SSet.{u}) _⦋m⦌}
    (h : ∀ j : Fin (m + 1), (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op y) : x = y := by
  apply stdSimplex.objEquiv.injective
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  exact congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) (h j)

/-- A simplex of a pullback is determined by its two projections. -/
lemma pullback_app_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {m : ℕ}
    {a b : (pullback f g) _⦋m⦌} (h₁ : (pullback.fst f g).app _ a = (pullback.fst f g).app _ b)
    (h₂ : (pullback.snd f g).app _ a = (pullback.snd f g).app _ b) : a = b := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext <;> apply yonedaEquiv.injective <;>
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply]

lemma exists_pullback_app {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {m : ℕ} (a : X _⦋m⦌)
    (b : Y _⦋m⦌) (hab : f.app _ a = g.app _ b) :
    ∃ c : (pullback f g) _⦋m⦌, (pullback.fst f g).app _ c = a ∧ (pullback.snd f g).app _ c = b :=
  ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) (yonedaEquiv.injective
    (by simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using hab))),
    by rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply],
    by rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]⟩

lemma pullback_id_app_ext {A : SSet.{u}} {p : A ⟶ Δ[1]} {m : ℕ}
    {a b : (pullback (𝟙 Δ[1]) p) _⦋m⦌}
    (h : (pullback.snd (𝟙 Δ[1]) p).app _ a = (pullback.snd (𝟙 Δ[1]) p).app _ b) : a = b := by
  have hc (c : (pullback (𝟙 Δ[1]) p) _⦋m⦌) : (pullback.fst (𝟙 Δ[1]) p).app _ c =
      p.app _ ((pullback.snd (𝟙 Δ[1]) p).app _ c) := by
    have := congrArg (fun φ => φ.app _ c) (pullback.condition (f := 𝟙 Δ[1]) (g := p))
    simpa only [Category.comp_id, NatTrans.comp_app, comp_apply] using this
  exact pullback_app_ext (by rw [hc, hc, h]) h

lemma vertexSlice_stdSimplexOne_ext {b : (Δ[1] : SSet.{u}) _⦋0⦌} {m : ℕ}
    {g g' : (vertexSlice Δ[1] b) _⦋m⦌}
    (hg : (vertexSlice.π _ b).app _ g = (vertexSlice.π _ b).app _ g') : g = g' := by
  apply Subtype.ext
  apply stdSimplexOne_ext
  intro j
  induction j using Fin.lastCases with
  | last => exact g.2.trans g'.2.symm
  | cast i =>
    rw [show SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i.castSucc = SimplexCategory.const ⦋0⦌ ⦋m⦌ i ≫
        SimplexCategory.mkHom ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl), op_comp, Functor.map_comp_apply,
      Functor.map_comp_apply]
    exact congrArg _ hg

lemma sliceEdge_π {B : SSet.{u}} (e : Δ[1] ⟶ B) :
    sliceEdge e ≫ vertexSlice.π B _ = e := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, sliceEdge, Equiv.apply_symm_apply]
  change B.map _ (B.map _ _) = _
  rw [← Functor.map_comp_apply, ← op_comp,
    show (SimplexCategory.mkHom ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ :
      ⦋1⦌ ⟶ ⦋1 + 1⦌) ≫ SimplexCategory.σ 1 = 𝟙 _ from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)),
    op_id, Functor.map_id_apply]

section Comparison

variable {A B : SSet.{u}} (p : A ⟶ B) (e : Δ[1] ⟶ B) (a₀ : A _⦋0⦌)
  (h : p.app _ a₀ = e.app _ (stdSimplex.obj₀Equiv.symm 0))

lemma cosliceComparison_fst : cosliceComparison p e a₀ h ≫ pullback.fst _ _ =
    pullback.fst (targetFiberι p e) (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h)) := by
  simp only [cosliceComparison, CosliceComparisonData.comparison, pullback.map]
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

lemma cosliceComparison_snd : cosliceComparison p e a₀ h ≫ pullback.snd _ _ =
    pullback.snd (targetFiberι p e) (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h)) ≫
      vertexCoslice.map (toSliceMap p e) (pullbackBaseVertex p e a₀ h) := by
  simp only [cosliceComparison, CosliceComparisonData.comparison, cosliceComparisonData,
    pullback.map]
  exact pullback.lift_snd _ _ _

lemma toSliceMap_snd : toSliceMap p e ≫ pullback.snd _ _ = pullback.snd e p := by
  simp only [toSliceMap, pullback.map, pullback.lift_snd, Category.comp_id]

lemma toSliceMap_fst : toSliceMap p e ≫ pullback.fst _ _ = pullback.fst e p ≫ sliceEdge e := by
  simp only [toSliceMap, pullback.map, pullback.lift_fst]

lemma pullbackBaseVertex_snd : (pullback.snd e p).app _ (pullbackBaseVertex p e a₀ h) = a₀ := by
  rw [pullbackBaseVertex, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

end Comparison

/-- The comparison (4.4.35.5) is a monomorphism, for every `p : A → B`, edge `v` of `B` and `a₀`
over `v(0)` (Cisinski 4.4.35).
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
theorem mono_cosliceComparison {A B : SSet.{u}} (p : A ⟶ B) (e : Δ[1] ⟶ B) (a₀ : A _⦋0⦌)
    (h : p.app _ a₀ = e.app _ (stdSimplex.obj₀Equiv.symm 0)) :
    Mono (cosliceComparison p e a₀ h) := by
  have e1 : cosliceComparison p e a₀ h ≫ pullback.fst _ _ = pullback.fst _ _ := by
    simp only [cosliceComparison, CosliceComparisonData.comparison, pullback.map]
    exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have e2 : cosliceComparison p e a₀ h ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ vertexCoslice.map (toSliceMap p e) (pullbackBaseVertex p e a₀ h) := by
    simp only [cosliceComparison, CosliceComparisonData.comparison, cosliceComparisonData,
      pullback.map]
    exact pullback.lift_snd _ _ _
  have e3 : toSliceMap p e ≫ pullback.snd _ _ = pullback.snd e p := by
    simp only [toSliceMap, pullback.map, pullback.lift_snd, Category.comp_id]
  suffices H : ∀ n, Mono ((cosliceComparison p e a₀ h).app n) from NatTrans.mono_of_mono_app _
  intro n
  induction n using Opposite.rec with | _ n =>
  obtain ⟨k⟩ := n
  rw [mono_iff_injective]
  intro s t hst
  have hfst :
      (pullback.fst (targetFiberι p e)
        (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h))).app _ s =
      (pullback.fst (targetFiberι p e)
        (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h))).app _ t := by
    have := congrArg ((pullback.fst (targetFiberι p e ≫ toSliceMap p e)
      (vertexCoslice.π _ ((toSliceMap p e).app _ (pullbackBaseVertex p e a₀ h)))).app _) hst
    rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, e1] at this
  have hπ : (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h)).app _
        ((pullback.snd (targetFiberι p e)
          (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h))).app _ s) =
      (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h)).app _
        ((pullback.snd (targetFiberι p e)
          (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h))).app _ t) := by
    have cs := congrArg (fun φ => φ.app _ s) (pullback.condition (f := targetFiberι p e)
      (g := vertexCoslice.π _ (pullbackBaseVertex p e a₀ h)))
    have ct := congrArg (fun φ => φ.app _ t) (pullback.condition (f := targetFiberι p e)
      (g := vertexCoslice.π _ (pullbackBaseVertex p e a₀ h)))
    simp only [NatTrans.comp_app_apply] at cs ct
    rw [← cs, ← ct, hfst]
  have hu : (toSliceMap p e).app _
        ((pullback.snd (targetFiberι p e)
          (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h))).app _ s).1 =
      (toSliceMap p e).app _
        ((pullback.snd (targetFiberι p e) (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h))).app _
          t).1 := by
    have := congrArg ((pullback.snd (targetFiberι p e ≫ toSliceMap p e)
      (vertexCoslice.π _ ((toSliceMap p e).app _ (pullbackBaseVertex p e a₀ h)))).app _) hst
    have es := congrArg (fun φ => φ.app _ s) e2
    have et := congrArg (fun φ => φ.app _ t) e2
    simp only [NatTrans.comp_app_apply] at es et
    rw [es, et] at this
    exact congrArg Subtype.val this
  refine pullback_app_ext hfst (Subtype.ext (pullback_app_ext ?_ ?_))
  · apply stdSimplexOne_ext
    intro j
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    congr 1
    induction j using Fin.cases with
    | zero =>
      exact ((pullback.snd (targetFiberι p e)
        (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h))).app _ s).2.trans
        ((pullback.snd (targetFiberι p e)
          (vertexCoslice.π _ (pullbackBaseVertex p e a₀ h))).app _ t).2.symm
    | succ i =>
      rw [show SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.succ = SimplexCategory.const ⦋0⦌ ⦋k⦌ i ≫
          SimplexCategory.mkHom ⟨Fin.succ, Fin.strictMono_succ.monotone⟩ from
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl), op_comp, Functor.map_comp_apply,
        Functor.map_comp_apply]
      exact congrArg _ hπ
  · have := congrArg ((pullback.snd (vertexSlice.π B (e.app _ (stdSimplex.obj₀Equiv.symm 1)))
      p).app _) hu
    rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, e3] at this

/-- Over `Δ¹` with `v = 1_{Δ¹}` the comparison (4.4.35.5) is an isomorphism, for every
`p : A → Δ¹` and `a₀` over `0`; in particular for the nerve `s₁ : Δ² → Δ¹` of the functor
`[2] → [1]` (Cisinski 4.4.35: an isomorphism when `p` is the nerve of a functor).
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
theorem isIso_cosliceComparison_stdSimplexOne {A : SSet.{u}} (p : A ⟶ Δ[1]) (a₀ : A _⦋0⦌)
    (h : p.app _ a₀ = (𝟙 Δ[1] : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ (stdSimplex.obj₀Equiv.symm 0)) :
    IsIso (cosliceComparison p (𝟙 Δ[1]) a₀ h) := by
  have hmono := mono_cosliceComparison p (𝟙 Δ[1]) a₀ h
  suffices H : ∀ n, IsIso ((cosliceComparison p (𝟙 Δ[1]) a₀ h).app n) from
    NatIso.isIso_of_isIso_app _
  intro n
  induction n using Opposite.rec with | _ n =>
  obtain ⟨k⟩ := n
  rw [isIso_iff_bijective]
  refine ⟨(mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hmono _), fun y => ?_⟩
  have ptw {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Z} (E : f ≫ g = f')
      (z : X _⦋k⦌) : g.app _ (f.app _ z) = f'.app _ z := by
    rw [← E, NatTrans.comp_app_apply]
  have ptw' {m : ℕ} {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Z} (E : f ≫ g = f')
      (z : X _⦋m⦌) : g.app _ (f.app _ z) = f'.app _ z := by
    rw [← E, NatTrans.comp_app_apply]
  have key (α' : A _⦋k + 1⦌) : ∃ σ : (pullback (𝟙 Δ[1]) p) _⦋k + 1⦌,
      (pullback.fst (𝟙 Δ[1]) p).app _ σ = p.app _ α' ∧ (pullback.snd (𝟙 Δ[1]) p).app _ σ = α' :=
    exists_pullback_app _ α' rfl
  let a' := pullbackBaseVertex p (𝟙 Δ[1]) a₀ h
  let u := toSliceMap p (𝟙 Δ[1])
  let x := (pullback.fst (targetFiberι p (𝟙 Δ[1]) ≫ u) (vertexCoslice.π _ (u.app _ a'))).app _ y
  let ω := (pullback.snd (targetFiberι p (𝟙 Δ[1]) ≫ u) (vertexCoslice.π _ (u.app _ a'))).app _ y
  let α : A _⦋k + 1⦌ := (pullback.snd (vertexSlice.π Δ[1] ((𝟙 Δ[1] : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _
    (stdSimplex.obj₀Equiv.symm 1))) p).app (op ⦋k + 1⦌) ω.1
  obtain ⟨σ, hσ1, hσ2⟩ := key α
  have hcone : (pullback (𝟙 Δ[1]) p).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op σ = a' := by
    apply pullback_id_app_ext
    rw [NatTrans.naturality_apply, hσ2, pullbackBaseVertex_snd]
    have := congrArg ((pullback.snd (vertexSlice.π Δ[1] _) p).app _) ω.2
    rw [NatTrans.naturality_apply, ptw' (toSliceMap_snd _ _), pullbackBaseVertex_snd] at this
    exact this
  have hy := congrArg (fun φ => φ.app _ y) (pullback.condition
    (f := targetFiberι p (𝟙 Δ[1]) ≫ u) (g := vertexCoslice.π _ (u.app _ a')))
  simp only [NatTrans.comp_app_apply] at hy
  obtain ⟨s, hs1, hs2⟩ := exists_pullback_app (f := targetFiberι p (𝟙 Δ[1]))
    (g := vertexCoslice.π _ a') x ⟨σ, hcone⟩ (by
      apply pullback_id_app_ext
      have := congrArg ((pullback.snd (vertexSlice.π Δ[1] _) p).app _) hy
      rw [ptw (toSliceMap_snd _ _)] at this
      rw [this]
      change (pullback.snd (vertexSlice.π Δ[1] _) p).app _
          ((pullback (vertexSlice.π Δ[1] _) p).map _ ω.1) =
        (pullback.snd (𝟙 Δ[1]) p).app _ ((pullback (𝟙 Δ[1]) p).map _ σ)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hσ2])
  refine ⟨s, pullback_app_ext ?_ ?_⟩
  · exact (ptw (cosliceComparison_fst p _ a₀ h) s).trans hs1
  · refine (ptw (cosliceComparison_snd p _ a₀ h) s).trans ?_
    refine (congrArg ((vertexCoslice.map u a').app _) hs2).trans ?_
    apply Subtype.ext
    change u.app _ σ = ω.1
    apply pullback_app_ext
    · refine (ptw' (toSliceMap_fst p _) σ).trans ?_
      apply vertexSlice_stdSimplexOne_ext
      refine (ptw' (sliceEdge_π _) _).trans (hσ1.trans ?_)
      exact (ptw' (pullback.condition (f := vertexSlice.π Δ[1] _) (g := p)) ω.1).symm
    · exact (ptw' (toSliceMap_snd p _) σ).trans hσ2

/-- The square (4.4.35.2) at `p = 1_{Δ¹}` (the nerve of the identity of `[1]`), the edge
`v = 1_{Δ¹}` and `a₀ = 0`.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def cosliceComparisonData_stdSimplexOne :
    CosliceComparisonData (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) :=
  cosliceComparisonData _ _ (v 0) rfl

/-- The square (4.4.35.2) at `p = s₁ : Δ² → Δ¹` (the nerve of the functor `[2] → [1]`,
`0 ↦ 0`, `1, 2 ↦ 1`), the edge `v = 0 → 1` of `Δ¹` and `a₀ = 0`.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def cosliceComparisonData_sigmaOne :
    CosliceComparisonData (SSet.stdSimplex.map (SimplexCategory.σ 1) : (Δ[2] : SSet.{u}) ⟶ Δ[1])
      (𝟙 Δ[1]) :=
  cosliceComparisonData _ _ (stdSimplex.obj₀Equiv.symm 0) rfl

/-- At the source's square for `p = v = 1_{Δ¹}`, the comparison (4.4.35.5) is an isomorphism.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
theorem isIso_comparison_stdSimplexOne :
    IsIso (cosliceComparisonData_stdSimplexOne.{u}).comparison :=
  isIso_cosliceComparison_stdSimplexOne (𝟙 Δ[1]) (v 0) rfl

end SSet.RightFibrationSanity
