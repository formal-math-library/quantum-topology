/-
The number at a new vertex is the dimension of the 2-category.
-/
import Canon.Lemmas.DouglasReutter.Dimension.Dual
import Canon.Lemmas.DouglasReutter.Dimension.Factorisation
import Canon.Lemmas.DouglasReutter.Moves.OneFive
import Canon.Lemmas.DouglasReutter.Reorder.Bend

/-!
# The balance at a new vertex

The identity that the proof of Lemma 4.3.6 of Douglas and Reutter leaves over: the labels through
a new vertex over a triangle weigh the dimension of the 2-category times that of the triangle.  It
follows from Proposition B.1, Corollaries B.4 and B.5 and the bent form of Lemma B.7, as a
1-morphism and its adjoint have equal dimensions.

* `DouglasReutter.Moves.sum_dim_sq`: the dimension of an object from its incoming 1-morphisms.
* `DouglasReutter.Moves.sum_dim_sq_tensorObj`: the dimension of a product from the fusion rules.
* `DouglasReutter.Moves.isBalanced_of`: the balance.
-/

universe w' w v u

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

section

variable {B : Type u} [Bicategory.{w, v} B]

/-- Precomposition with an equality is an equivalence. -/
theorem isEquivalence_precomp_eqToHom {a a' b : B} (e : a = a') :
    (precomp b (eqToHom e)).IsEquivalence := by
  subst e
  rw [eqToHom_refl]
  exact Functor.isEquivalence_of_iso (leftUnitorNatIso a b).symm

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- A complete family carried along an equivalence of categories of 1-morphisms. -/
noncomputable def HomFamily.map {A X A' X' : B} (R : HomFamily A X) (F : (A ⟶ X) ⥤ (A' ⟶ X'))
    [F.IsEquivalence] : HomFamily A' X' where
  card := R.card
  hom i := F.obj (R.hom i)
  simple i := have := R.simple i; simple_obj F _
  eq_of_iso i j := fun ⟨e⟩ => R.eq_of_iso i j ⟨F.preimageIso e⟩
  exists_iso f _ :=
    have : Simple (F.obj (F.objPreimage f)) := Simple.of_iso (F.objObjPreimageIso f)
    let ⟨i, ⟨e⟩⟩ := R.exists_iso _ ((simple_obj_iff F (F.objPreimage f)).1 this)
    ⟨i, ⟨(F.objObjPreimageIso f).symm ≪≫ F.mapIso e⟩⟩

end

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- Isomorphic 1-morphisms have equal dimensions. -/
theorem dim_congr_iso {A X : B} {f g : A ⟶ X} (e : f ≅ g) : h.dim S f = h.dim S g := by
  change h.endUnitEquiv (S.backTrace (𝟙 f)) = h.endUnitEquiv (S.backTrace (𝟙 g))
  rw [← e.hom_inv_id, S.backTrace_comp_comm, e.inv_hom_id]

/-- An equality in front does not change the dimension. -/
theorem dim_eqToHom_comp {A A' X : B} (e : A = A') (f : A' ⟶ X) :
    h.dim S (eqToHom e ≫ f) = h.dim S f := by
  subst e
  exact dim_congr_iso h S (eqToIso (Bicategory.Strict.id_comp f))

omit [IsAlgClosed k] in
/-- An equality in front of the source passes to the target of a space of 2-morphisms. -/
theorem finrank_eqToHom_comp_hom {A A' X : B} (e : A = A') (f : A' ⟶ X) (g : A ⟶ X) :
    Module.finrank k (eqToHom e ≫ f ⟶ g) = Module.finrank k (f ⟶ eqToHom e.symm ≫ g) := by
  subst e
  exact (Linear.homCongr k (eqToIso (Bicategory.Strict.id_comp f))
    (eqToIso (Bicategory.Strict.id_comp g)).symm).finrank_eq

include h S in
/-- The two spaces of 2-morphisms between two 1-morphisms have equal dimensions. -/
theorem finrank_hom_flip {A X : B} (f g : A ⟶ X) :
    Module.finrank k (f ⟶ g) = Module.finrank k (g ⟶ f) :=
  have := h.isPerfPair_tracePairing S f g
  (h.tracePairing S f g).toPerfPair.finrank_eq.trans Subspace.dual_finrank_eq

/-- **The factorisations counted** (Corollary B.6): the dimensions of the spaces of 2-morphisms to
the factorisations give the dimension. -/
theorem sum_dim_mul_finrank [CharZero k] {A D E : B} (O : ObjectFamily B)
    (R : ∀ i, HomFamily A (O.obj i)) (G : ∀ i, HomFamily (M.tensorObj (O.obj i) D) E)
    (f : M.tensorObj A D ⟶ E) :
    ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ *
      ∑ j, h.dim S ((R i).hom j) * ∑ l, h.dim S ((G i).hom l) *
        (Module.finrank k (f ⟶ (M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l) : k) =
      h.dim S f := by
  refine Eq.trans ?_ (sum_contraction_backTrace h S O R G f (𝟙 f))
  refine Finset.sum_congr rfl fun i _ => congrArg _ <| Finset.sum_congr rfl fun j _ =>
    congrArg _ <| Finset.sum_congr rfl fun l _ => congrArg _ ?_
  have : FiniteDimensional k (f ⟶ (M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  rw [contraction_backTrace_comp, show Linear.leftComp k
    ((M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l) (𝟙 f) = LinearMap.id from
      LinearMap.ext fun a => Category.id_comp a, LinearMap.trace_id]

/-- The loop of a 1-morphism into a simple object is the ratio of the dimensions. -/
theorem exists_rightTrace_eq_smul {A X : B} (hX : IsSimple X) (g : A ⟶ X) :
    ∃ r : k, P.rightTrace (𝟙 g) = r • 𝟙 (𝟙 X) ∧ h.dim S g = r * h.objDim S X := by
  have := h.locallyLinear
  have := h.isPresemisimple.simple_id_of_isSimple hX
  obtain ⟨r, hr⟩ := h.exists_eq_smul_id (𝟙 X) (P.rightTrace (𝟙 g))
  refine ⟨r, hr, ?_⟩
  change h.endUnitEquiv (S.backTrace (𝟙 g)) = _
  rw [← S.backTrace_rightTrace, hr, h.backTrace_smul, map_smul]
  rfl

/-- A scalar loop comes out of a composite. -/
theorem dim_comp_of_rightTrace {a b c : B} {p : a ⟶ b} (t : b ⟶ c) {r : k}
    (hr : P.rightTrace (𝟙 p) = r • 𝟙 (𝟙 b)) : h.dim S (p ≫ t) = r * h.dim S t := by
  have := h.locallyLinear
  change h.endUnitEquiv (S.backTrace (𝟙 (p ≫ t))) = _
  rw [← id_whiskerRight, ← S.backTrace_rightTrace, P.toPlanarPivotal.rightTrace_whiskerRight,
    S.backTrace_rightTrace, hr, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, id_whiskerRight, Category.id_comp (λ_ t).hom, Iso.inv_hom_id,
    h.backTrace_smul, map_smul]
  rfl

/-- **Dimensions are relatively multiplicative** (Proposition B.1) on the right side of an
associator. -/
theorem objDim_mul_dim_assocRight {A X C D E : B} (hD : IsSimple D)
    (g : M.tensorObj X C ⟶ D) (t : M.tensorObj A D ⟶ E) :
    h.objDim S D * h.dim S (assocRight M g t) = h.dim S g * h.dim S t := by
  have := h.locallyLinear
  obtain ⟨r, hr, hg⟩ := exists_rightTrace_eq_smul h S hD g
  have hr' : P.rightTrace (𝟙 ((M.tensorLeft A).obj g)) = r • 𝟙 (𝟙 (M.tensorObj A D)) := by
    rw [← (M.tensorLeft A).map_id, P.rightTrace_tensorLeft, hr, h.tensorLeft_map_smul,
      (M.tensorLeft A).map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [hg, assocRight, dim_comp_of_rightTrace h S t hr']
  ring

/-- The dimension of a 1-morphism into the unit object is the trace of its identity. -/
theorem dim_eq_rightTrace {Z : B} (f : Z ⟶ M.tensorUnit) :
    h.dim S f = h.endUnitEquiv (P.rightTrace (𝟙 f)) := by
  obtain ⟨r, hr, hf⟩ := exists_rightTrace_eq_smul h S h.isSimple_tensorUnit f
  rw [hf, hr, h.objDim_tensorUnit, map_smul]
  change _ = r • h.endUnitEquiv 1
  rw [map_one, smul_eq_mul]

/-- Bending with the fold keeps the dimension. -/
theorem dim_bend {A X : B} (f : A ⟶ X) :
    h.dim S ((M.tensorRight (S.dualObj X)).obj f ≫ S.ev X) = h.dim S f := by
  rw [dim_eq_rightTrace, ← id_whiskerRight, ← (M.tensorRight (S.dualObj X)).map_id]
  rfl

/-- Bending with the fold of a dual object keeps the dimension. -/
theorem dim_bendDual {A X : B} (f : A ⟶ S.dualObj X) :
    h.dim S ((M.tensorRight X).obj f ≫ S.evDual X) = h.dim S f := by
  rw [dim_eq_rightTrace, ← id_whiskerRight, ← (M.tensorRight X).map_id,
    ← Reorder.backTrace_eq_rightTrace_evDual]
  rfl

/-- **The dimension of an object from its incoming 1-morphisms** (Corollary B.4). -/
theorem sum_dim_sq [CharZero k] (O : ObjectFamily B) {Y : B}
    (G : ∀ i, HomFamily (O.obj i) Y) :
    ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ *
      ∑ l, h.dim S ((G i).hom l) * h.dim S ((G i).hom l) = h.objDim S Y := by
  have := h.locallyLinear
  have := h.isFinitePresemisimple
  let R := fun i => (nonempty_homFamily h Y (O.obj i)).some
  let T : (𝟙 Y ⟶ 𝟙 Y) →ₗ[k] k :=
    { toFun := fun x => h.endUnitEquiv (S.backTrace x)
      map_add' := fun x y => by
        rw [h.backTrace_add]
        exact map_add h.endUnitEquiv _ _
      map_smul' := fun r x => by
        rw [h.backTrace_smul]
        exact map_smul h.endUnitEquiv _ _ }
  have key := congrArg T (sum_smul_rightTrace_id_dual h S O R)
  simp only [map_sum, map_smul, smul_eq_mul] at key
  have hT : ∀ i j, T (P.rightTrace (𝟙 (P.dual ((R i).hom j)))) =
      h.dim S (P.dual ((R i).hom j)) := fun i j =>
    congrArg h.endUnitEquiv (S.backTrace_rightTrace _)
  simp only [hT, dim_dual] at key
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  let R' : HomFamily (O.obj i) Y :=
    { card := (R i).card
      hom := fun j => P.dual ((R i).hom j)
      simple := fun j =>
        have := (R i).simple j
        IsFinitePresemisimple.simple_of_biadjunction (k := k) (P.biadjunction _)
      eq_of_iso := fun a b ⟨e⟩ => (R i).eq_of_iso a b
        ⟨((conjugateIsoEquiv (P.adj ((R i).hom a)) (P.adj ((R i).hom b))).symm e).symm⟩
      exists_iso := fun g hg => by
        have := IsFinitePresemisimple.simple_of_biadjunction (k := k) (P.biadjunction g)
        obtain ⟨j, ⟨e⟩⟩ := (R i).exists_iso (P.dual g) this
        exact ⟨j, ⟨((conjugateIsoEquiv (P.adj ((R i).hom j)) (P.adj (P.dual g))) e ≪≫
          eqToIso (P.dual_dual g)).symm⟩⟩ }
  refine (G i).sum_eq R' _ _ fun l j ⟨e⟩ => ?_
  rw [dim_congr_iso h S e]
  exact congrArg₂ (· * ·) (dim_dual h S _) (dim_dual h S _)

/-- **The dimension of a product from the fusion rules**: the first step in the proof of
Corollary B.5. -/
theorem sum_dim_sq_tensorObj [CharZero k] (hS : S.IsSpherical) (O : ObjectFamily B) {A C : B}
    (R : ∀ i, HomFamily (M.tensorObj (O.obj i) C) A) :
    ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ *
      ∑ l, h.dim S ((R i).hom l) * h.dim S ((R i).hom l) = h.objDim S A * h.objDim S C := by
  let T := M.tensorObj C (S.dualObj A)
  let G := fun i => (nonempty_homFamily h (O.obj i) (S.dualObj T)).some
  trans h.objDim S (S.dualObj T)
  · rw [← sum_dim_sq h S O G]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := S.isEquivalence_bend M (M.tensorObj (O.obj i) C) A
    have := S.isEquivalence_bendDual (O.obj i) T
    have := isEquivalence_precomp_eqToHom (b := M.tensorUnit)
      (M.tensorObj_assoc (O.obj i) C (S.dualObj A)).symm
    let F := (M.tensorRight (S.dualObj A) ⋙ postcomp _ (S.ev A) :
      (M.tensorObj (O.obj i) C ⟶ A) ⥤ _) ⋙
        precomp M.tensorUnit (eqToHom (M.tensorObj_assoc (O.obj i) C (S.dualObj A)).symm)
    let F' := (M.tensorRight T ⋙ postcomp _ (S.evDual T) :
      (O.obj i ⟶ S.dualObj T) ⥤ _)
    have hF : ∀ x, h.dim S (F.obj x) = h.dim S x := fun x =>
      (dim_eqToHom_comp h S _ _).trans (dim_bend h S x)
    have hF' : ∀ y, h.dim S (F'.obj y) = h.dim S y := fun y => dim_bendDual h S y
    refine (Finset.sum_congr rfl fun l _ => ?_).trans ((((R i).map F).sum_eq ((G i).map F')
      (fun l => h.dim S (((R i).map F).hom l) * h.dim S (((R i).map F).hom l))
      (fun l => h.dim S (((G i).map F').hom l) * h.dim S (((G i).map F').hom l))
      fun l j ⟨e⟩ => by rw [dim_congr_iso h S e]).trans (Finset.sum_congr rfl fun l _ => ?_))
    · exact (congrArg₂ (· * ·) (hF _) (hF _)).symm
    · exact congrArg₂ (· * ·) (hF' _) (hF' _)
  · rw [h.objDim_dualObj S hS, h.objDim_tensorObj, h.objDim_dualObj S hS, mul_comm]

/-- **The balance at a new vertex**: the last step in the proof of Lemma 4.3.6. -/
theorem isBalanced_of [CharZero k] (hS : S.IsSpherical) : IsBalanced h S := by
  intro o03 o35 o05 _ s35 _ t035 _ E04 E34 E45 R034 R045 R345
  have h35 := h.objDim_ne_zero S s35
  -- the sums through the edge `04` give the dimension of the right side of the associator
  trans ∑ i34, (h.simpleDim S ⟨E34.obj i34, E34.isSimple _⟩)⁻¹ *
    ∑ i45, (h.simpleDim S ⟨E45.obj i45, E45.isSimple _⟩)⁻¹ *
    ∑ j345, h.dim S ((R345 i34 i45).hom j345) *
      h.dim S (assocRight M ((R345 i34 i45).hom j345) t035)
  · refine (sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun i34 _ => congrArg _ <|
      (sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun i45 _ => congrArg _ ?_))
    refine ((Finset.sum_congr rfl fun i04 _ => congrArg _ <|
      (Finset.sum_congr rfl fun j034 _ => congrArg _ <| sum_mul_sum_comm _ _ _).trans
        (sum_mul_sum_comm _ _ _)).trans (sum_mul_sum_comm _ _ _)).trans
      (Finset.sum_congr rfl fun j345 _ => congrArg _ ?_)
    refine Eq.trans ?_ ((sum_dim_mul_finrank h S E04 (fun i => R034 i i34) (fun i => R045 i i45)
      (eqToHom (M.tensorObj_assoc o03 (E34.obj i34) (E45.obj i45)) ≫
        assocRight M ((R345 i34 i45).hom j345) t035)).trans (dim_eqToHom_comp h S _ _))
    refine Finset.sum_congr rfl fun i04 _ => congrArg _ <| Finset.sum_congr rfl fun j034 _ =>
      congrArg _ <| Finset.sum_congr rfl fun j045 _ => congrArg _ <| congrArg Nat.cast ?_
    exact ((finrank_eqToHom_comp_hom _ _ _).trans (finrank_hom_flip h S _ _)).symm
  -- these are the fusion rules of `35`
  calc
    _ = ∑ i45, (h.simpleDim S ⟨E45.obj i45, E45.isSimple _⟩)⁻¹ *
          ∑ i34, (h.simpleDim S ⟨E34.obj i34, E34.isSimple _⟩)⁻¹ *
          ∑ j345, h.dim S ((R345 i34 i45).hom j345) * h.dim S ((R345 i34 i45).hom j345) *
            (h.dim S t035 / h.objDim S o35) := by
      refine (sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun i45 _ => congrArg _ <|
        Finset.sum_congr rfl fun i34 _ => congrArg _ <| Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_div_assoc', eq_div_iff h35, mul_assoc _ _ (h.objDim S o35), mul_assoc,
        ← objDim_mul_dim_assocRight h S s35]
      ring
    _ = ∑ i45, (h.simpleDim S ⟨E45.obj i45, E45.isSimple _⟩)⁻¹ *
          (h.objDim S o35 * h.objDim S (E45.obj i45) * (h.dim S t035 / h.objDim S o35)) := by
      refine Finset.sum_congr rfl fun i45 _ => congrArg _ ?_
      rw [← sum_dim_sq_tensorObj h S hS E34 fun i34 => R345 i34 i45, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i34 _ => by rw [← Finset.sum_mul, mul_assoc]
    _ = h.dim S t035 * ∑ i45, h.objDim S (E45.obj i45) /
          h.simpleDim S ⟨E45.obj i45, E45.isSimple i45⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i45 _ => ?_
      field_simp
    _ = _ := by
      rw [h.sum_objDim_div_simpleDim S (fun i => ⟨E45.obj i, E45.isSimple i⟩)
        E45.eq_of_equivalence (fun X => E45.exists_equivalence X.1 X.2), mul_comm]

end DouglasReutter.Moves
