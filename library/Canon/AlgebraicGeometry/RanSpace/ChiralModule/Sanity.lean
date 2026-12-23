import Canon.AlgebraicGeometry.RanSpace.ChiralModule
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Topology.Order

universe v u

open CategoryTheory Limits Opposite Triangulated

namespace ChiralModuleSanity

/-- Over modes with the discrete topology every module is a chiral module at `x`. -/
theorem isDiscrete_of_discreteTopology (R : Type u) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (M : ModuleCat.{v} R) : ModuleCat.isDiscrete R M :=
  fun _ => isOpen_discrete _

/-- The zero module is a chiral module at `x`, whatever the topology of the modes. -/
theorem isDiscrete_zero (R : Type u) [Ring R] [TopologicalSpace R] :
    ModuleCat.isDiscrete R (ModuleCat.of R PUnit.{u + 1}) := fun m => by
  have : {r : R | r • m = 0} = Set.univ := Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [this]
  exact isOpen_univ

/-- Over nontrivial modes with the indiscrete topology the regular module is not discrete
(the annihilator `{0}` of `1` is not open). -/
theorem not_isDiscrete_self_of_indiscrete (R : Type u) [Ring R] [Nontrivial R]
    [TopologicalSpace R] [IndiscreteTopology R] : ¬ ModuleCat.isDiscrete R (ModuleCat.of R R) := by
  intro h
  have h1 : IsOpen {r : R | r * 1 = 0} := h (1 : R)
  rcases (IndiscreteTopology.isOpen_iff _).1 h1 with h1 | h1
  · exact (Set.eq_empty_iff_forall_notMem.1 h1) 0
      (by simp only [mul_one, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff])
  · have : (1 : R) ∈ {r : R | r * 1 = 0} := h1 ▸ Set.mem_univ _
    simp only [mul_one, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff, one_ne_zero] at this

/-- `ModuleCat.isDiscrete` is an alias: its full subcategory is Canon's `DiscreteModuleCat`, which
is `A-mod^ch_x`. -/
theorem isDiscrete_fullSubcategory_eq (R : Type u) [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    (ModuleCat.isDiscrete.{v} R).FullSubcategory = ChiralModuleCat.{v} R :=
  rfl

/-- `oblv_A : A-mod^ch_x → Vect` is faithful. -/
theorem oblv_faithful (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R]
    [TopologicalSpace R] [IsTopologicalRing R] : (ChiralModuleCat.oblv.{v} k R).Faithful := by
  unfold ChiralModuleCat.oblv
  infer_instance

/-- `W_κ–mod♥` is not all modules: the regular module over indiscrete modes is excluded. -/
theorem not_isHeartModule_self_of_indiscrete (R : Type u) [Ring R] [Nontrivial R]
    [TopologicalSpace R] [IndiscreteTopology R] :
    ¬ WAlgebra.isHeartModule R (ModuleCat.of R R) :=
  not_isDiscrete_self_of_indiscrete R

/-- Over modes with the discrete topology, every module lies in `W_κ–mod♥`. -/
theorem isHeartModule_of_discreteTopology (R : Type u) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (M : ModuleCat.{v} R) : WAlgebra.isHeartModule R M :=
  isDiscrete_of_discreteTopology R M

/-- The step filtration, `F_i = V` for `i ≥ 0` and `F_i = 0` for `i < 0`. -/
def stepFiltration (k V : Type*) [Semiring k] [AddCommMonoid V] [Module k V] :
    ℤ → Submodule k V :=
  fun i => if 0 ≤ i then ⊤ else ⊥

/-- The step filtration of `k` is bounded from below. -/
theorem stepFiltration_isBoundedBelow (k : Type u) [Field k] :
    Submodule.IsBoundedBelowFiltration (stepFiltration k k) := by
  refine ⟨IsFiltration.mk_int _ ?_, -1, fun i hi => ?_⟩
  · intro a b hab
    simp only [stepFiltration]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  · simp only [stepFiltration, if_neg (show ¬ (0 ≤ i) by omega)]

/-- The constant filtration `F_i = k` is not bounded from below. -/
theorem const_not_isBoundedBelow (k : Type u) [Field k] :
    ¬ Submodule.IsBoundedBelowFiltration (fun _ : ℤ => (⊤ : Submodule k k)) := by
  rintro ⟨-, n, hn⟩
  exact top_ne_bot (hn n le_rfl)

/-- A family vanishing off `0` is not a filtration (not increasing), though `0` for `i ≪ 0`. -/
theorem bump_not_isBoundedBelow (k : Type u) [Field k] :
    ¬ Submodule.IsBoundedBelowFiltration
      (fun i : ℤ => if i = 0 then (⊤ : Submodule k k) else ⊥) := by
  rintro ⟨hF, -⟩
  have h : (⊤ : Submodule k k) ≤ ⊥ := by
    simpa only [le_bot_iff, top_ne_bot, ↓reduceIte, one_ne_zero] using
      hF.1 (show (0 : ℤ) ≤ 1 by norm_num)
  exact top_ne_bot (le_bot_iff.1 h)

/-- `⸣lim⸣` over a category with an initial object `i₀` is `F i₀`. -/
theorem proLim_of_isInitial {I : Type u} [SmallCategory I] {C : Type*} [Category.{u} C]
    (F : I ⥤ C) {i₀ : I} (h : IsInitial i₀) :
    Nonempty (F.proLim ≅ coyoneda.obj (op (F.obj i₀))) :=
  ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal h.op (F.op ⋙ coyoneda)⟩⟩

/-- Through `oblv = 𝟭` every functor upgrades (to itself). -/
theorem upgrade_id {C V : Type*} [Category C] [Category V] (Ψ : C ⥤ V) :
    Nonempty (Functor.Upgrade Ψ (𝟭 V)) :=
  ⟨⟨Ψ, Ψ.rightUnitor⟩⟩

/-- The identity of `Discrete Bool` does not upgrade through the constant functor at `false`. -/
theorem not_upgrade_const :
    IsEmpty (Functor.Upgrade (𝟭 (Discrete Bool)) ((Functor.const (Discrete Bool)).obj ⟨false⟩)) :=
  ⟨fun U => Bool.false_ne_true (Discrete.eq_of_hom (U.iso.app ⟨true⟩).hom)⟩

section Modif

variable {𝒜 𝒰 : Type u} [Category.{v} 𝒜] [Category.{v} 𝒰]

/-- The trivial modification `(A, id)`. -/
def trivialModif (j : 𝒜 ⥤ 𝒰) (A : 𝒜) : ChiralAlgebra.Modif j A :=
  ⟨CostructuredArrow.mk (𝟙 (j.obj A)), show IsIso (𝟙 (j.obj A)) from inferInstance⟩

/-- `A` itself, with the identity, is a modification of `A`. -/
theorem modif_nonempty (j : 𝒜 ⥤ 𝒰) (A : 𝒜) : Nonempty (ChiralAlgebra.Modif j A) :=
  ⟨trivialModif j A⟩

/-- Every modification `A'` of `A` has `A'|_{X-x} ≅ A|_{X-x}`. -/
theorem modif_restrict_iso (j : 𝒜 ⥤ 𝒰) (A : 𝒜) (M : ChiralAlgebra.Modif j A) :
    Nonempty (j.obj M.obj.left ≅ j.obj A) := by
  have : IsIso M.obj.hom := M.property
  exact ⟨asIso M.obj.hom⟩

/-- With no room to modify (`j = 𝟭`), any two modifications are isomorphic. -/
theorem modif_id_iso (A : 𝒜) (M N : ChiralAlgebra.Modif (𝟭 𝒜) A) : Nonempty (M ≅ N) := by
  have : IsIso M.obj.hom := M.property
  have : IsIso N.obj.hom := N.property
  exact ⟨ObjectProperty.isoMk _ (CostructuredArrow.isoMk
    (asIso M.obj.hom ≪≫ (asIso N.obj.hom).symm)
    (by simp only [Functor.id_obj, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv,
      Functor.id_map, Category.assoc, IsIso.inv_hom_id, Category.comp_id]))⟩

/-- With `j = 𝟭`, `(A, id)` is initial in `Modif(A)`. -/
noncomputable def trivialModifIsInitial (A : 𝒜) : IsInitial (trivialModif (𝟭 𝒜) A) :=
  IsInitial.ofUniqueHom
    (fun M => by
      have : IsIso M.obj.hom := M.property
      exact ObjectProperty.homMk (CostructuredArrow.homMk (asIso M.obj.hom).inv
        (by simp only [Functor.id_obj, trivialModif, CostructuredArrow.mk_left, asIso_inv,
          Functor.id_map, IsIso.inv_hom_id, CostructuredArrow.mk_hom_eq_self])))
    (fun M f => by
      have : IsIso M.obj.hom := M.property
      have w := CostructuredArrow.w f.hom
      refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)
      refine (cancel_mono M.obj.hom).1 ?_
      change f.hom.left ≫ M.obj.hom = (asIso M.obj.hom).inv ≫ M.obj.hom
      simp only [trivialModif, Functor.id_map, CostructuredArrow.mk_hom_eq_self] at w
      exact w.trans (asIso M.obj.hom).inv_hom_id.symm)

/-- A Lie-* modification `L'` of `L` has `L'|_{X-x} ≅ L|_{X-x}`. -/
theorem lieStar_modif_restrict_iso (j : 𝒜 ⥤ 𝒰) (L : 𝒜) (M : LieStarAlgebra.Modif j L) :
    Nonempty (j.obj M.obj.left ≅ j.obj L) := by
  have : IsIso M.obj.hom := M.property
  exact ⟨asIso M.obj.hom⟩

variable {D V : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Category V] [Preadditive V]
  [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]

/-- A modification whose `D`-module is in `D^{≤ -1}` is connective. -/
theorem modifConn_of_le_neg_one (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D) (A : 𝒜)
    (M : ChiralAlgebra.Modif j A) (h : t.le (-1) (u.obj M.obj.left)) :
    ChiralAlgebra.modifConn j u t A M :=
  t.le_monotone (show (-1 : ℤ) ≤ 0 by norm_num) _ h

/-- A connective modification has its `D`-module in `D^{≤ 1}`. -/
theorem le_one_of_modifConn (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D) (A : 𝒜)
    (M : ChiralAlgebra.Modif j A) (h : ChiralAlgebra.modifConn j u t A M) :
    t.le 1 (u.obj M.obj.left) :=
  t.le_monotone (show (0 : ℤ) ≤ 1 by norm_num) _ h

/-- Degree `0` is pinned: a connective modification whose `D`-module is in `D^{≥ 1}` has zero
`D`-module. -/
theorem isZero_of_modifConn_of_ge_one (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D) (A : 𝒜)
    (M : ChiralAlgebra.Modif j A) (h : ChiralAlgebra.modifConn j u t A M)
    (h' : t.ge 1 (u.obj M.obj.left)) : IsZero (u.obj M.obj.left) := by
  rw [IsZero.iff_id_eq_zero]
  exact t.zero' (𝟙 _) h h'

/-- A Lie-* modification whose `D`-module is in `D^{≤ -1}` is connective. -/
theorem lieStar_modifConn_of_le_neg_one (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D) (L : 𝒜)
    (M : LieStarAlgebra.Modif j L) (h : t.le (-1) (u.obj M.obj.left)) :
    LieStarAlgebra.modifConn j u t L M :=
  t.le_monotone (show (-1 : ℤ) ≤ 0 by norm_num) _ h

/-- `Modif^conn(L)` excludes objects: a connective Lie-* modification whose `D`-module is in
`D^{≥ 1}` has zero `D`-module. -/
theorem lieStar_isZero_of_modifConn_of_ge_one (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D)
    (L : 𝒜) (M : LieStarAlgebra.Modif j L) (h : LieStarAlgebra.modifConn j u t L M)
    (h' : t.ge 1 (u.obj M.obj.left)) : IsZero (u.obj M.obj.left) := by
  rw [IsZero.iff_id_eq_zero]
  exact t.zero' (𝟙 _) h h'

/-- `Modif^{conn,≥-m}(A) ⊂ Modif^{conn,≥-m'}(A)` for `m ≤ m'`. -/
theorem modifConnGE_mono (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D) (fib : 𝒜 ⥤ V)
    (tV : TStructure V) (A : 𝒜) {m m' : ℤ} (h : m ≤ m') :
    ChiralAlgebra.modifConnGE j u t fib tV A m ≤ ChiralAlgebra.modifConnGE j u t fib tV A m' := by
  rintro M ⟨hc, hge, hle⟩
  exact ⟨hc, tV.ge_antitone (show -m' ≤ -m by omega) _ hge, hle⟩

/-- `Modif^{conn,≥-m}(A) ⊂ Modif^{conn,ev-c}(A)`. -/
theorem modifConnGE_le_modifConnEvC (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D) (fib : 𝒜 ⥤ V)
    (tV : TStructure V) (A : 𝒜) (m : ℤ) :
    ChiralAlgebra.modifConnGE j u t fib tV A m ≤ ChiralAlgebra.modifConnEvC j u t fib tV A :=
  le_iSup (fun m => ChiralAlgebra.modifConnGE j u t fib tV A m) m

/-- An eventually coconnective modification is connective with fibre `A'_x ∈ Vect^{≤ 0}`. -/
theorem modifConn_of_modifConnEvC (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D) (fib : 𝒜 ⥤ V)
    (tV : TStructure V) (A : 𝒜) (M : ChiralAlgebra.Modif j A)
    (hM : ChiralAlgebra.modifConnEvC j u t fib tV A M) :
    ChiralAlgebra.modifConn j u t A M ∧ tV.le 0 (fib.obj M.obj.left) := by
  obtain ⟨m, hc, -, hle⟩ := (ObjectProperty.prop_iSup_iff _ _).1 hM
  exact ⟨hc, hle⟩

/-- The bound `≥ -m` is pinned: a modification in `Modif^{conn,≥-m}(A)` whose fibre `A'_x` is in
`Vect^{≤ -m-1}` has zero fibre. -/
theorem isZero_fib_of_modifConnGE_of_le (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D)
    (fib : 𝒜 ⥤ V) (tV : TStructure V) (A : 𝒜) (m : ℤ) (M : ChiralAlgebra.Modif j A)
    (h : ChiralAlgebra.modifConnGE j u t fib tV A m M)
    (h' : tV.le (-m - 1) (fib.obj M.obj.left)) : IsZero (fib.obj M.obj.left) := by
  rw [IsZero.iff_id_eq_zero]
  exact tV.zero_of_isLE_of_isGE (𝟙 _) (-m - 1) (-m) (by omega) ⟨h'⟩ ⟨h.2.1⟩

/-- Eventual coconnectivity is pinned: a modification in `Modif^{conn,ev-c}(A)` whose fibre `A'_x`
is in `Vect^{≤ n}` for every `n` has zero fibre. -/
theorem isZero_fib_of_modifConnEvC_of_le (j : 𝒜 ⥤ 𝒰) (u : 𝒜 ⥤ D) (t : TStructure D)
    (fib : 𝒜 ⥤ V) (tV : TStructure V) (A : 𝒜) (M : ChiralAlgebra.Modif j A)
    (h : ChiralAlgebra.modifConnEvC j u t fib tV A M)
    (h' : ∀ n : ℤ, tV.le n (fib.obj M.obj.left)) : IsZero (fib.obj M.obj.left) := by
  obtain ⟨m, -, hge, -⟩ := (ObjectProperty.prop_iSup_iff _ _).1 h
  rw [IsZero.iff_id_eq_zero]
  exact tV.zero_of_isLE_of_isGE (𝟙 _) (-m - 1) (-m) (by omega) ⟨h' _⟩ ⟨hge⟩

/-- `U^ch` is left adjoint to the forgetful functor: `Hom(U^ch L, A) ≃ Hom(L, A)`. -/
theorem universalEnvelope_homEquiv {ℒ : Type*} [Category ℒ] (forget : 𝒜 ⥤ ℒ)
    [forget.IsRightAdjoint] (L : ℒ) (A : 𝒜) :
    Nonempty (((ChiralAlgebra.universalEnvelope forget).obj L ⟶ A) ≃ (L ⟶ forget.obj A)) :=
  ⟨(Adjunction.ofIsRightAdjoint forget).homEquiv L A⟩

/-- If the forgetful functor is the identity, `U^ch(L) ≅ L`. -/
theorem universalEnvelope_id [(𝟭 𝒜).IsRightAdjoint] (L : 𝒜) :
    Nonempty ((ChiralAlgebra.universalEnvelope (𝟭 𝒜)).obj L ≅ L) :=
  ⟨(Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint (𝟭 𝒜)) Adjunction.id).app L⟩

end Modif

/-- With no room to modify (`j = 𝟭`), `P_{A,x} ≅ A_x` (the fibre of `(A, id)`). -/
theorem proProjectiveGenerator_id {𝒜 : Type u} [SmallCategory 𝒜] (A : 𝒜) (k : Type u)
    [CommRing k] {ℳ : Type*} [Category.{u} ℳ] {oblv : ℳ ⥤ ModuleCat.{u} k}
    (Φ : ChiralAlgebra.VacuumFibers (𝟭 𝒜) A k ℳ oblv) :
    Nonempty (Φ.proProjectiveGenerator ≅ coyoneda.obj (op (Φ.fiber.obj (trivialModif (𝟭 𝒜) A)))) :=
  proLim_of_isInitial Φ.fiber (trivialModifIsInitial A)

/-- With no room to modify (`j = 𝟭`), the vacuum vectors are determined by the vacuum vector
`1_{A,x}` of `(A, id)`: `1_{A',x}` is its image along the unique map `(A, id) → (A', e)`. -/
theorem vacuum_eq_map_trivialModif {𝒜 : Type u} [SmallCategory 𝒜] (A : 𝒜) (k : Type u)
    [CommRing k] {ℳ : Type*} [Category.{u} ℳ] {oblv : ℳ ⥤ ModuleCat.{u} k}
    (Φ : ChiralAlgebra.VacuumFibers (𝟭 𝒜) A k ℳ oblv) (M : ChiralAlgebra.Modif (𝟭 𝒜) A) :
    Φ.vacuum.val M = (Φ.fiber ⋙ oblv ⋙ forget (ModuleCat.{u} k)).map
      ((trivialModifIsInitial A).to M) (Φ.vacuum.val (trivialModif (𝟭 𝒜) A)) :=
  (Φ.vacuum.property _).symm

/-- `P_{A,x}` lives in `Pro(A-mod^ch_x)` for the large `A-mod^ch_x = ChiralModuleCat R`; with
`j = 𝟭`, `P_{A,x} ≅ A_x` there. -/
theorem proProjectiveGenerator_chiralModuleCat_id {𝒜 : Type u} [SmallCategory 𝒜] (A : 𝒜)
    (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R] [TopologicalSpace R]
    [IsTopologicalRing R] (Φ : ChiralAlgebra.VacuumFibers (𝟭 𝒜) A k (ChiralModuleCat.{u} R)
      (ChiralModuleCat.oblv k R)) :
    Nonempty (Φ.proProjectiveGenerator ≅ coyoneda.obj (op (Φ.fiber.obj (trivialModif (𝟭 𝒜) A)))) :=
  proProjectiveGenerator_id A k Φ

end ChiralModuleSanity

