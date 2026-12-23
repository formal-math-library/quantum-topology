import Canon.AlgebraicTopology.Spectrum.SModule.Central
import Canon.Lemmas.StableHomotopy.BasedSetModel

universe u v

open CategoryTheory Limits

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure.SAlgebra

/-- Every map `η : X → A` into a commutative S-algebra is central. -/
theorem isCentral_of_comm (A : L.CommSAlgebra) {X : 𝕃.Algebra} (η : X ⟶ A.carrier.obj) :
    A.toSAlgebra.IsCentral η := by
  unfold IsCentral
  conv_lhs => rw [← A.mul_comm]
  rw [← Category.assoc, L.braid_naturality_left, Category.assoc]

/-- The identity `R → R` is a central map of S-algebras exactly when `R` is commutative,
`φ ∘ τ = φ`. -/
theorem exists_centralHom_id_iff (R : L.SAlgebra) :
    (∃ f : CentralHom R R, f.hom = 𝟙 _) ↔
      (L.braid R.carrier.obj R.carrier.obj).hom ≫ R.mul = R.mul := by
  constructor
  · rintro ⟨f, hf⟩
    have h : (L.smash.map f.hom).app R.carrier.obj ≫ R.mul =
        (L.braid _ _).hom ≫ (L.smash.obj R.carrier.obj).map f.hom ≫ R.mul := f.isCentral
    rw [hf] at h
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h.symm
  · intro hc
    refine ⟨⟨𝟙 _, Category.comp_id _, ?_, ?_⟩, rfl⟩
    · simp only [Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp]
    · change (L.smash.map (𝟙 _)).app R.carrier.obj ≫ R.mul =
        (L.braid _ _).hom ≫ (L.smash.obj R.carrier.obj).map (𝟙 _) ≫ R.mul
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      exact hc.symm

/-- Along a central map of S-algebras `f : R → A`, the action `φ_A ∘ (f ∧ 1) : R ∧ A → A` is
associative: `A` is a left `R`-module (the first step of EKMM Lemma VII.1.3). -/
theorem CentralHom.act_assoc {R A : L.SAlgebra} (f : CentralHom R A) :
    (L.smash.map R.mul).app A.carrier.obj ≫ (L.smash.map f.hom).app A.carrier.obj ≫ A.mul =
      (L.assoc R.carrier.obj R.carrier.obj A.carrier.obj).hom ≫
        (L.smash.obj R.carrier.obj).map ((L.smash.map f.hom).app A.carrier.obj ≫ A.mul) ≫
          (L.smash.map f.hom).app A.carrier.obj ≫ A.mul :=
  ((restrictScalars f.hom f.hom_unit f.hom_mul).obj (L.selfRModule A)).obj.act_assoc

/-- Centrality of `η : X → A` is exactly the equalizing condition `φ ∘ η = φ^τ ∘ η` of left and
right multiplication `A ⇉ F_𝕃(A, A)`. -/
theorem isCentral_iff_comp_leftMul_eq (A : L.SAlgebra) {X : 𝕃.Algebra} (η : X ⟶ A.carrier.obj) :
    A.IsCentral η ↔ η ≫ A.leftMul = η ≫ A.rightMul := by
  unfold leftMul rightMul
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
    (Equiv.injective _).eq_iff]
  simp only [Functor.flip_obj_map]
  rw [← Category.assoc (L.smash.map η |>.app A.carrier.obj), L.braid_naturality_left,
    Category.assoc]
  rfl

/-- A map `η : X → A` out of an S-module is central exactly when it factors through the
inclusion `C(A) → A` of the center (EKMM Remark VII.1.2). -/
theorem isCentral_iff_exists_lift [HasEqualizers 𝕃.Algebra] (A : L.SAlgebra) {X : 𝕃.Algebra}
    (hX : L.IsSModule X) (η : X ⟶ A.carrier.obj) :
    A.IsCentral η ↔ ∃ g : X ⟶ A.center, g ≫ A.centerι = η := by
  rw [isCentral_iff_comp_leftMul_eq]
  have : IsIso (L.unitMap.app X) := hX
  constructor
  · intro h
    refine ⟨inv (L.unitMap.app X) ≫ (L.smash.obj L.sphere).map (equalizer.lift η h), ?_⟩
    have hn : (L.smash.obj L.sphere).map η ≫ L.unitMap.app A.carrier.obj =
        L.unitMap.app X ≫ η := L.unitMap.naturality η
    simp only [centerι, Category.assoc]
    rw [← Functor.map_comp_assoc, equalizer.lift_ι, hn, IsIso.inv_hom_id_assoc]
  · rintro ⟨g, rfl⟩
    have h1 : L.unitMap.app A.carrier.obj ≫ A.leftMul =
        (L.smash.obj L.sphere).map A.leftMul ≫ L.unitMap.app _ := (L.unitMap.naturality _).symm
    have h2 : L.unitMap.app A.carrier.obj ≫ A.rightMul =
        (L.smash.obj L.sphere).map A.rightMul ≫ L.unitMap.app _ := (L.unitMap.naturality _).symm
    simp only [centerι, Category.assoc]
    rw [h1, h2, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, equalizer.condition]

/-- A commutative S-algebra is its own center, `C(A) → A` is an isomorphism. -/
theorem isIso_centerι_of_comm [HasEqualizers 𝕃.Algebra] (A : L.CommSAlgebra) :
    IsIso A.toSAlgebra.centerι := by
  have h : A.toSAlgebra.rightMul = A.toSAlgebra.leftMul := by
    unfold rightMul leftMul
    rw [A.mul_comm]
  have : IsIso (L.unitMap.app A.carrier.obj) := A.carrier.property
  have : IsIso (equalizer.ι A.toSAlgebra.leftMul A.toSAlgebra.rightMul) := equalizer.ι_of_eq h.symm
  unfold centerι
  infer_instance

end LSmashStructure.SAlgebra

end CoordinateFree

namespace CoordinateFree.CentralExample

open BasedSetModel

/-- The product of the ring `ℤ`, as an S-algebra over based sets, is commutative. -/
theorem intSAlgebra_mul_comm :
    (pointedSmash.braid intSAlgebra.carrier.obj intSAlgebra.carrier.obj).hom ≫ intSAlgebra.mul =
      intSAlgebra.mul :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · exact (fn_intMul_some b a).trans ((Int.mul_comm b.1 a.1).trans (fn_intMul_some a b).symm)

/-- The identity of the commutative S-algebra `ℤ` over based sets is a central map. -/
theorem exists_centralHom_id_int :
    ∃ f : LSmashStructure.SAlgebra.CentralHom intSAlgebra intSAlgebra, f.hom = 𝟙 _ :=
  (LSmashStructure.SAlgebra.exists_centralHom_id_iff intSAlgebra).2 intSAlgebra_mul_comm

end CoordinateFree.CentralExample

namespace CoordinateFree.CentralDegenerate

open BasedSetModel

/-- The one point based set. -/
abbrev zeroAlg : Alg := mkAlg PUnit PUnit.unit

/-- The zero map of based sets. -/
def algHom (A B : Alg) : A ⟶ B :=
  toMk A (fun _ => PUnit.unit) rfl ≫ ofMk B (fun _ => pt B) rfl

/-- The zero S-algebra over based sets. -/
def trivialSAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨zeroAlg, isSModule zeroAlg⟩
  unit := algHom _ _
  mul := algHom _ _
  mul_assoc := hom_ext' fun _ => rfl
  unit_mul := hom_ext' fun _ => rfl
  mul_unit := hom_ext' fun _ => rfl

/-- A module over the zero S-algebra has only its base point: the unit of the algebra is zero. -/
theorem eq_pt (M : trivialSAlgebra.Mod) (x : car M.obj.carrier) : x = pt M.obj.carrier := by
  by_contra h
  have e : fn (smMap trivialSAlgebra.unit (𝟙 M.obj.carrier) ≫ M.obj.act)
      (some (⟨some (), Option.some_ne_none _⟩, ⟨x, h⟩)) = x :=
    congrArg (fun f : smObj sphere M.obj.carrier ⟶ M.obj.carrier =>
      fn f (some (⟨some (), Option.some_ne_none _⟩, ⟨x, h⟩))) M.obj.act_unit
  change fn M.obj.act (pair
      (fo trivialSAlgebra.unit (⟨some (), Option.some_ne_none _⟩ : Pt sphere))
    (fo (𝟙 M.obj.carrier) ⟨x, h⟩)) = x at e
  rw [show fo trivialSAlgebra.unit (⟨some (), Option.some_ne_none _⟩ : Pt sphere) = none from
    dif_pos rfl, pair_none_left] at e
  exact h (e.symm.trans (fn_base M.obj.act))

instance (A : Alg) (M : trivialSAlgebra.Mod) : Subsingleton (A ⟶ M.obj.carrier) :=
  ⟨fun _ _ => hom_ext' fun _ => (eq_pt M _).trans (eq_pt M _).symm⟩

end CoordinateFree.CentralDegenerate
