import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Basic
import Canon.AlgebraicTopology.SimplicialSpace.SegalSpace
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet.modelCategoryQuillen

namespace RezkBasicSanity

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}

/-- The one-point simplicial set. -/
abbrev pointSSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u + 1}

/-- The empty simplicial set is a Kan complex: every horn has a simplex, so none maps into it. -/
instance emptySSet_kanComplex : SSet.KanComplex emptySSet.{u} := by
  refine (HomotopicalAlgebra.fibration_iff _).2 ?_
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact ⟨fun {f} {_} _ =>
    PEmpty.elim (f.app _ (SSet.horn.face k (k.succAbove 0) (Fin.succAbove_ne k 0)))⟩

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K,
        Relation.EqvGen (fun a b : X ⟶ K => Nonempty (SSet.Homotopy a b)) a b →
        Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (SSet.Homotopy a b))
          (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hr =>
        exact Relation.EqvGen.rel _ _ ⟨SSet.RelativeMorphism.Homotopy.precomp hr.some
          (SSet.RelativeMorphism.botEquiv.symm (inv f)) (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- Maps out of a constant simplicial object are determined in degree `0` (`[0]` is terminal). -/
def constHomEquiv {C : Type*} [Category C] (F : SimplicialObject C) (c : C) :
    ((Functor.const SimplexCategoryᵒᵖ).obj c ⟶ F) ≃ (c ⟶ F.obj (op ⦋0⦌)) where
  toFun f := f.app (op ⦋0⦌)
  invFun g :=
    { app := fun m => g ≫ F.map (SimplexCategory.isTerminalZero.from m.unop).op
      naturality := fun m m' h => by
        have e : (SimplexCategory.isTerminalZero.from m.unop).op ≫ h =
            (SimplexCategory.isTerminalZero.from m'.unop).op :=
          Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
        rw [← e]
        simp }
  left_inv f := NatTrans.ext (funext fun m =>
    (f.naturality (SimplexCategory.isTerminalZero.from m.unop).op).symm.trans (Category.id_comp _))
  right_inv g := by
    change g ≫ F.map (SimplexCategory.isTerminalZero.from ⦋0⦌).op = g
    rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 _),
      op_id, F.map_id, Category.comp_id]

/-- Maps out of a discrete simplicial space `K` are maps from `K` into the points
`[n] ↦ (X_n)_0`. -/
def discreteHomEquiv (K : SSet.{u}) (X : SimplicialObject SSet.{u}) :
    (SSet.discreteSpace.obj K ⟶ X) ≃ (K ⟶ SimplicialObject.row0.obj X) where
  toFun φ :=
    { app := fun n => (φ.app n).app (op ⦋0⦌)
      naturality := fun _ _ h => NatTrans.congr_app (φ.naturality h) (op ⦋0⦌) }
  invFun ψ :=
    { app := fun n => (constHomEquiv (X.obj n) (K.obj n)).symm (ψ.app n)
      naturality := fun n n' h => by
        ext m x
        exact (congrArg (fun y => (X.obj n').map (SimplexCategory.isTerminalZero.from m.unop).op y)
          (ConcreteCategory.congr_hom (ψ.naturality h) x)).trans
            (ConcreteCategory.congr_hom ((X.map h).naturality _) (ψ.app n x)).symm }
  left_inv φ := NatTrans.ext (funext fun n =>
    (constHomEquiv (X.obj n) (K.obj n)).left_inv (φ.app n))
  right_inv ψ := NatTrans.ext (funext fun n =>
    (constHomEquiv (X.obj n) (K.obj n)).right_inv (ψ.app n))

/-- Every simplex is the total degeneracy of its `0`-th vertex. -/
def IsDiscrete (Z : SSet.{u}) : Prop :=
  ∀ (m : SimplexCategory) (z : Z.obj (op m)),
    Z.map (SimplexCategory.isTerminalZero.from m).op (Z.map (SimplexCategory.const ⦋0⦌ m 0).op z)
      = z

lemma isDiscrete_const (S : Type u) :
    IsDiscrete ((Functor.const SimplexCategoryᵒᵖ).obj S) :=
  fun _ _ => rfl

lemma isDiscrete_of_isLimit {J : Type*} [Category J] {F : J ⥤ SSet.{u}} {c : Cone F}
    (hc : IsLimit c) (hF : ∀ j, IsDiscrete (F.obj j)) : IsDiscrete c.pt := by
  intro m z
  apply SSet.yonedaEquiv.symm.injective
  refine hc.hom_ext fun j => SSet.yonedaEquiv.injective ?_
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact hF j m _

lemma isDiscrete_of_isTerminal {Z : SSet.{u}} (hZ : IsTerminal Z) : IsDiscrete Z :=
  isDiscrete_of_isLimit (F := Functor.empty _) (c := asEmptyCone Z) hZ (fun j => j.as.elim)

/-- In a discrete simplicial set both ends of an edge agree. -/
lemma IsDiscrete.δ_zero_eq_δ_one {Z : SSet.{u}} (hZ : IsDiscrete Z) (e : Z _⦋1⦌) :
    Z.δ 0 e = Z.δ 1 e := by
  have key : ∀ g : ⦋0⦌ ⟶ ⦋1⦌, Z.map g.op e = Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e := by
    intro g
    conv_lhs => rw [← hZ _ e]
    rw [← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.isTerminalZero.hom_ext (g ≫ _) (𝟙 _), op_id, Functor.map_id_apply]
  exact (key _).trans (key _).symm

/-- A map into a discrete simplicial set taking every vertex to `z` is constant. -/
lemma IsDiscrete.eq_const {X Z : SSet.{u}} (hZ : IsDiscrete Z) (f : X ⟶ Z) (z : Z _⦋0⦌)
    (hf : ∀ x : X _⦋0⦌, f.app _ x = z) : f = SSet.const z := by
  ext m x
  induction m using Opposite.rec with | op m => ?_
  change f.app _ x = Z.map (m.const _ 0).op z
  rw [← hZ m (f.app _ x), ← NatTrans.naturality_apply, hf,
    SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from m) (m.const _ 0)]

/-- A map into a discrete simplicial set identifies the two ends of every edge. -/
lemma IsDiscrete.app_δ_eq {X Z : SSet.{u}} (hZ : IsDiscrete Z) (f : X ⟶ Z) (e : X _⦋1⦌) :
    f.app _ (X.δ 0 e) = f.app _ (X.δ 1 e) := by
  simp only [SimplicialObject.δ]
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact hZ.δ_zero_eq_δ_one _

/-- Every map between discrete simplicial sets is a Kan fibration. -/
lemma rlp_J_of_isDiscrete {Z W : SSet.{u}} (hZ : IsDiscrete Z) (hW : IsDiscrete W) (p : Z ⟶ W) :
    J.rlp p := by
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  have hk : SSet.stdSimplex.obj₀Equiv.symm k ∈ (SSet.horn.{u} (n + 1) k).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨k.succAbove 0, Fin.succAbove_ne k 0, ?_⟩
    rintro ⟨y, hy⟩
    exact Fin.succAbove_ne k 0 hy.symm
  let vk : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ := ⟨_, hk⟩
  have hΔ : ∀ {Y : SSet.{u}} (_ : IsDiscrete Y) (f : Δ[n + 1] ⟶ Y) (x : Δ[n + 1] _⦋0⦌),
      f.app _ x = f.app _ (SSet.stdSimplex.obj₀Equiv.symm k) := by
    intro Y hY f x
    rcases le_total (x 0) k with h | h
    · have := hY.app_δ_eq f (SSet.stdSimplex.edge (n + 1) (x 0) k h)
      convert this.symm using 2 <;> ext t <;> fin_cases t <;> rfl
    · have := hY.app_δ_eq f (SSet.stdSimplex.edge (n + 1) k (x 0) h)
      convert this using 2 <;> ext t <;> fin_cases t <;> rfl
  constructor
  intro a b sq
  have hΛ : ∀ x : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌, a.app _ x = a.app _ vk := by
    rintro ⟨x, hx⟩
    rcases n with _ | n
    · have : x = SSet.stdSimplex.obj₀Equiv.symm k := by
        rw [SSet.mem_horn_iff_notMem_range] at hx
        obtain ⟨j, hjk, hj⟩ := hx
        ext t
        fin_cases t
        change (x 0 : ℕ) = (k : ℕ)
        by_contra hne
        apply hj ⟨0, ?_⟩
        rw [Ne, Fin.ext_iff] at hjk
        rw [Fin.ext_iff]
        have := (x 0).isLt
        have := j.isLt
        have := k.isLt
        omega
      subst this
      rfl
    · have hc : ∀ a b : Fin (n + 3), k = a ∨ k = b →
          ({k, a, b} : Finset (Fin (n + 3))).card ≤ n + 2 := fun a b hk' =>
        (Finset.card_le_card (t := {a, b}) (by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
          rcases hk' with rfl | rfl <;> tauto)).trans (Finset.card_le_two.trans (by omega))
      rcases le_total (x 0) k with h | h
      · let e := SSet.horn.edge (n + 2) k (x 0) k h (hc _ _ (Or.inr rfl))
        have e1 : (⟨x, hx⟩ : (Λ[n + 2, k] : SSet.{u}) _⦋0⦌) = (Λ[n + 2, k] : SSet.{u}).δ 1 e :=
          Subtype.ext (by ext t; fin_cases t; rfl)
        have e2 : vk = (Λ[n + 2, k] : SSet.{u}).δ 0 e := Subtype.ext (by ext t; fin_cases t; rfl)
        rw [e1, e2]
        exact (hZ.app_δ_eq a e).symm
      · let e := SSet.horn.edge (n + 2) k k (x 0) h (hc _ _ (Or.inl rfl))
        have e1 : (⟨x, hx⟩ : (Λ[n + 2, k] : SSet.{u}) _⦋0⦌) = (Λ[n + 2, k] : SSet.{u}).δ 0 e :=
          Subtype.ext (by ext t; fin_cases t; rfl)
        have e2 : vk = (Λ[n + 2, k] : SSet.{u}).δ 1 e := Subtype.ext (by ext t; fin_cases t; rfl)
        rw [e1, e2]
        exact hZ.app_δ_eq a e
  have hl : Λ[n + 1, k].ι ≫ SSet.const (a.app _ vk) = a := by
    rw [SSet.comp_const]
    exact (hZ.eq_const a _ hΛ).symm
  have hr : SSet.const (a.app _ vk) ≫ p = b := by
    rw [SSet.const_comp]
    refine (hW.eq_const b _ fun x => ?_).symm
    rw [hΔ hW b x]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) vk).symm
  exact ⟨⟨{ l := SSet.const (a.app _ vk), fac_left := hl, fac_right := hr }⟩⟩

/-- Constant simplicial sets are Kan complexes. -/
instance kanComplex_const (S : Type u) :
    SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj S) := by
  refine (HomotopicalAlgebra.fibration_iff _).2 ?_
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  exact rlp_J_of_isDiscrete (isDiscrete_const S) (isDiscrete_of_isTerminal terminalIsTerminal) _

/-- Homotopic maps into a discrete simplicial set agree on vertices. -/
lemma IsDiscrete.app_eq_of_homotopy {X Z : SSet.{u}} (hZ : IsDiscrete Z) {a b : X ⟶ Z}
    (H : SSet.Homotopy a b) (x : X _⦋0⦌) : a.app _ x = b.app _ x := by
  let E : (X ⊗ Δ[1]) _⦋1⦌ := ⟨X.σ 0 x, SSet.stdSimplex.edge 1 0 1 (by decide)⟩
  have h0 : (X ⊗ Δ[1]).δ 1 E = SSet.ι₀.app _ x := by
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ X (i := 0)) x
    · ext t; fin_cases t; rfl
  have h1 : (X ⊗ Δ[1]).δ 0 E = SSet.ι₁.app _ x := by
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self X (i := 0)) x
    · ext t; fin_cases t; rfl
  have e0 : a.app _ x = H.h.app _ (SSet.ι₀.app _ x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ _) x).symm
  have e1 : b.app _ x = H.h.app _ (SSet.ι₁.app _ x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ _) x).symm
  rw [e0, e1, ← h0, ← h1]
  exact (hZ.app_δ_eq H.h E).symm

/-- A fan in `SSet` whose every degree is a product of sets gives an isomorphism `Pi.lift`. -/
lemma isIso_piLift_of_bijective {ι : Type} {P : SSet.{u}} {Q : ι → SSet.{u}}
    (g : ∀ i, P ⟶ Q i)
    (hg : ∀ m, Function.Bijective fun (x : P.obj m) (i : ι) => (g i).app m x) :
    IsIso (Pi.lift g) := by
  have hc : IsLimit (Fan.mk P g) := evaluationJointlyReflectsLimits _ fun m =>
    Classical.choice <| (Types.isLimit_iff _).2 fun s hs => by
      obtain ⟨x, hx⟩ := (hg m).2 fun i => s ⟨i⟩
      refine ⟨x, fun j => congr_fun hx j.as, fun y hy => (hg m).1 ?_⟩
      exact funext fun i => (hy ⟨i⟩).trans (congr_fun hx i).symm
  have : Pi.lift g = (hc.conePointUniqueUpToIso (limit.isLimit _)).hom :=
    Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π]
      exact (IsLimit.conePointUniqueUpToIso_hom_comp hc (limit.isLimit _) ⟨i⟩).symm
  rw [this]
  infer_instance

/-- `Map_sS(F(k), X) ≈ X_k` on points: maps `F(k) ⟶ X` correspond to the points of `X_k`.
Catalogue: ht-con-representable-simplicial-space. -/
theorem representableSpace_homEquiv (k : ℕ) (X : SimplicialObject SSet.{u}) :
    Nonempty ((SSet.representableSpace.obj ⦋k⦌ ⟶ X) ≃ (X.obj (op ⦋k⦌)) _⦋0⦌) :=
  ⟨(discreteHomEquiv Δ[k] X).trans SSet.yonedaEquiv⟩

/-- `F(1)_0` is the discrete space on `Δ([0], [1])`: its `1`-simplices are exactly two (they
would be three if `F(1)` were the constant simplicial space on `Δ[1]`).
Catalogue: ht-con-representable-simplicial-space. -/
theorem representableSpace_one_zero_simplices :
    Nonempty ((((SSet.representableSpace.{0}.obj ⦋1⦌).obj (op ⦋0⦌)) _⦋1⦌) ≃ Fin 2) :=
  ⟨(SSet.stdSimplex.obj₀Equiv (n := 1) : (Δ[1] : SSet.{0}) _⦋0⦌ ≃ Fin 2)⟩

section
open MonoidalClosed.FunctorCategory

/-- `(Y^X)_0 ≈ Map_sS(X, Y)` on points: the points of `(Y^X)_0` are the maps `X ⟶ Y`.
Catalogue: ht-def-internal-hom-cartesian-closed-structure-of-simplicial-spaces. -/
theorem ihom_zero_points_equiv (X Y : SimplicialObject SSet.{0}) :
    Nonempty ((𝟙_ SSet.{0} ⟶ ((ihom X).obj Y).obj (op ⦋0⦌)) ≃ (X ⟶ Y)) :=
  ⟨(constHomEquiv ((ihom X).obj Y) (𝟙_ SSet.{0})).symm.trans
    (((ihom.adjunction X).homEquiv _ _).symm.trans ((ρ_ X).homCongr (Iso.refl Y)))⟩

end

/-- The edge `α_1 = (1, 2)` of `Δ[3]` lies in `G(3)`.
Catalogue: ht-con-spine-segal-core-of-the-k-simplex. -/
theorem segalCore_edge_mem :
    SSet.stdSimplex.edge 3 1 2 (by decide) ∈ (SSet.stdSimplex.segalCore.{0} 3).obj (op ⦋1⦌) := by
  simp only [SSet.stdSimplex.segalCore, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion, SSet.stdSimplex.mem_face_iff]
  decide

/-- The long edge `(0, 2)` of `Δ[2]` does not lie in `G(2)`.
Catalogue: ht-con-spine-segal-core-of-the-k-simplex. -/
theorem segalCore_long_edge_not_mem :
    SSet.stdSimplex.edge 2 0 2 (by decide) ∉ (SSet.stdSimplex.segalCore.{0} 2).obj (op ⦋1⦌) := by
  simp only [SSet.stdSimplex.segalCore, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion, SSet.stdSimplex.mem_face_iff]
  decide

/-- Degenerate case: `G(0) = F(0)`.
Catalogue: ht-con-spine-segal-core-of-the-k-simplex. -/
theorem segalCore_zero : SSet.stdSimplex.segalCore.{0} 0 = ⊤ :=
  le_antisymm le_top (le_sup_of_le_left (le_iSup_of_le 0 (le_of_eq
    ((congrArg SSet.stdSimplex.face (by decide : ({0} : Finset (Fin 1)) = Finset.univ)).trans
      (SSet.stdSimplex.face_univ 0)).symm)))

/-- `G(n)` agrees with `SSet.stdSimplex.spine n` of
`Canon.AlgebraicTopology.SimplicialSpace.SegalSpace` (catalogue
qt-con-tower-of-model-structures-on-simplicial-spaces): for `n ≥ 1` every vertex face lies in an
edge face, and for `n = 0` both are `Δ[0]`.
Catalogue: ht-con-spine-segal-core-of-the-k-simplex. -/
theorem segalCore_eq_spine (n : ℕ) :
    SSet.stdSimplex.segalCore.{u} n = SSet.stdSimplex.spine.{u} n := by
  apply le_antisymm
  · refine sup_le (iSup_le fun j => ?_)
      (iSup_le fun i => le_sup_of_le_right (le_iSup_of_le i le_rfl))
    rcases n with _ | m
    · exact le_sup_of_le_left (le_of_eq (congrArg _ (by ext t; fin_cases t; fin_cases j; rfl)))
    · let i : Fin (m + 1) := ⟨min j.val m, by omega⟩
      refine le_sup_of_le_right (le_iSup_of_le i ?_)
      rw [SSet.stdSimplex.face_le_face_iff]
      intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ, i]
      omega
  · exact sup_le (le_sup_of_le_left (le_iSup_of_le 0 le_rfl)) (le_sup_of_le_right le_rfl)

/-- The spine edges `(i, i + 1)` of `Δ[k]` lie in `G(k)`. -/
theorem segalCore_spine_edge_mem (k : ℕ) (i : Fin k) :
    SSet.stdSimplex.edge k i.castSucc i.succ (Fin.castSucc_le_succ i) ∈
      (SSet.stdSimplex.segalCore.{0} k).obj (op ⦋1⦌) := by
  simp only [SSet.stdSimplex.segalCore, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion, SSet.stdSimplex.mem_face_iff]
  refine Or.inr ⟨i, fun t => ?_⟩
  fin_cases t
  exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)]

/-- `F(n)` covers itself.
Catalogue: ht-def-cover-of-f-n. -/
theorem isCover_top (n : ℕ) : SSet.stdSimplex.IsCover (⊤ : (Δ[n] : SSet.{0}).Subcomplex) := by
  refine ⟨le_top, fun d x _ => ⟨0, Fin.last n, ?_, le_top, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.lt_def.2 (by simpa using h))
  · rw [SSet.stdSimplex.mem_face_iff]
    intro a
    simp [Fin.le_last]

/-- The vertices of `Δ[1]` alone do not cover `F(1)` (they miss the Segal core).
Catalogue: ht-def-cover-of-f-n. -/
theorem not_isCover_vertices :
    ¬ SSet.stdSimplex.IsCover (⨆ j : Fin 2, SSet.stdSimplex.face.{0} {j}) := by
  rintro ⟨hs, -⟩
  have h := hs _ (segalCore_spine_edge_mem 1 0)
  revert h
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, SSet.stdSimplex.mem_face_iff]
  decide

/-- The empty subobject is not a cover (it misses the Segal core).
Catalogue: ht-def-cover-of-f-n. -/
theorem not_isCover_bot : ¬ SSet.stdSimplex.IsCover (⊥ : (Δ[1] : SSet.{0}).Subcomplex) :=
  fun h => h.1 _ (segalCore_spine_edge_mem 1 0)

/-- The Segal core `G(n)` is a cover of `F(n)`.
Catalogue: ht-def-cover-of-f-n. -/
theorem isCover_segalCore (n : ℕ) : SSet.stdSimplex.IsCover (SSet.stdSimplex.segalCore.{0} n) := by
  refine ⟨le_rfl, fun d x hx => ?_⟩
  rcases n with _ | m
  · refine ⟨0, 0, Or.inr rfl, ?_, ?_⟩
    · rw [show Finset.Icc (0 : Fin 1) 0 = {0} by decide]
      exact le_sup_of_le_left (le_iSup (fun j : Fin 1 => SSet.stdSimplex.face.{0} {j}) 0)
    · rw [SSet.stdSimplex.mem_face_iff]
      intro t
      simp [Fin.fin_one_eq_zero]
  · have hIcc : ∀ i : Fin (m + 1),
        SSet.stdSimplex.face.{0} (Finset.Icc i.castSucc i.succ) ≤
          SSet.stdSimplex.segalCore (m + 1) := fun i => by
      rw [show Finset.Icc i.castSucc i.succ = {i.castSucc, i.succ} by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Fin.le_def,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega]
      exact le_sup_of_le_right
        (le_iSup (fun i : Fin (m + 1) => SSet.stdSimplex.face.{0} {i.castSucc, i.succ}) i)
    simp only [SSet.stdSimplex.segalCore, Subfunctor.max_obj, Subfunctor.iSup_obj,
      Set.mem_union, Set.mem_iUnion, SSet.stdSimplex.mem_face_iff] at hx
    rcases hx with ⟨j, hj⟩ | ⟨i, hi⟩
    · let i : Fin (m + 1) := ⟨min j.val m, by omega⟩
      refine ⟨i.castSucc, i.succ, Or.inl Fin.castSucc_lt_succ, hIcc i,
        (SSet.stdSimplex.mem_face_iff _ _).2 fun t => ?_⟩
      have := hj t
      rw [Finset.mem_singleton] at this
      rw [this, Finset.mem_Icc]
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, i]
      omega
    · refine ⟨i.castSucc, i.succ, Or.inl Fin.castSucc_lt_succ, hIcc i,
        (SSet.stdSimplex.mem_face_iff _ _).2 fun t => ?_⟩
      have := hi t
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rw [Finset.mem_Icc]
      rcases this with h | h <;> rw [h] <;> simp [Fin.le_def]

/-- `G(n)` is the smallest cover of `F(n)`: it lies in every cover.
Catalogue: ht-def-cover-of-f-n. -/
theorem segalCore_le_of_isCover {n : ℕ} (G : (Δ[n] : SSet.{0}).Subcomplex)
    (hG : SSet.stdSimplex.IsCover G) : SSet.stdSimplex.segalCore n ≤ G :=
  hG.1

/-- `face {0, 1} ∪ face {2, 3}` contains every vertex of `Δ[3]` and is a union of interval faces,
but misses the spine edge `(1, 2)`, so it is not a cover.
Catalogue: ht-def-cover-of-f-n. -/
theorem not_isCover_face01_sup_face23 :
    ¬ SSet.stdSimplex.IsCover
      (SSet.stdSimplex.face.{0} ({0, 1} : Finset (Fin 4)) ⊔ SSet.stdSimplex.face {2, 3}) := by
  rintro ⟨hs, -⟩
  have h := hs _ (segalCore_spine_edge_mem 3 1)
  revert h
  simp only [Subfunctor.max_obj, Set.mem_union, SSet.stdSimplex.mem_face_iff]
  decide

/-- The interval clause of `IsCover` is discriminating: `∂Δ[2]` contains `G(2)` but is not a
cover, since its edge `(0, 2)` lies in no interval face contained in it.
Catalogue: ht-def-cover-of-f-n. -/
theorem segalCore_le_boundary_two_not_isCover :
    SSet.stdSimplex.segalCore.{0} 2 ≤ ∂Δ[2] ∧
      ¬ SSet.stdSimplex.IsCover (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) := by
  constructor
  · rw [SSet.boundary_eq_iSup]
    refine sup_le (iSup_le fun j => ?_) (iSup_le fun i => ?_)
    · refine le_iSup_of_le (if j = 0 then 1 else 0) ?_
      rw [SSet.stdSimplex.face_le_face_iff]
      fin_cases j <;> decide
    · refine le_iSup_of_le (if i = 0 then 2 else 0) ?_
      rw [SSet.stdSimplex.face_le_face_iff]
      fin_cases i <;> decide
  · rintro ⟨-, h⟩
    have hx : SSet.stdSimplex.edge 2 0 2 (by decide) ∈
        (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      exact ⟨1, fun ⟨t, ht⟩ => by fin_cases t <;> simp_all [SSet.stdSimplex.edge]⟩
    obtain ⟨i, j, -, hle, hmem⟩ := h 1 _ hx
    rw [SSet.stdSimplex.mem_face_iff] at hmem
    have h0 : (0 : Fin 3) ∈ Finset.Icc i j := hmem 0
    have h1 : (2 : Fin 3) ∈ Finset.Icc i j := hmem 1
    have hIcc : Finset.Icc i j = Finset.univ := by
      revert h0 h1; fin_cases i <;> fin_cases j <;> decide
    rw [hIcc, SSet.stdSimplex.face_univ] at hle
    have ht : SSet.stdSimplex.triangle 0 1 2 (by decide) (by decide) ∈
        (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := hle _ (by trivial)
    obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range _).1 ht
    fin_cases k
    exacts [hk ⟨0, rfl⟩, hk ⟨1, rfl⟩, hk ⟨2, rfl⟩]

/-- The arrows `0 → 2`, `1 → 2`, `1 → 3` are edges of `Z(3)`.
Catalogue: ht-con-the-zig-zag-category-z-3. -/
theorem zigZag_edges_mem :
    SSet.stdSimplex.edge 3 0 2 (by decide) ∈ (SSet.stdSimplex.zigZag.{0}).obj (op ⦋1⦌) ∧
      SSet.stdSimplex.edge 3 1 2 (by decide) ∈ (SSet.stdSimplex.zigZag.{0}).obj (op ⦋1⦌) ∧
      SSet.stdSimplex.edge 3 1 3 (by decide) ∈ (SSet.stdSimplex.zigZag.{0}).obj (op ⦋1⦌) := by
  simp only [SSet.stdSimplex.zigZag, Subfunctor.max_obj, Set.mem_union,
    SSet.stdSimplex.mem_face_iff]
  decide

/-- The edges `0 → 1`, `2 → 3`, `0 → 3` of `F(3)` are not in `Z(3)`, nor is the `2`-simplex
`(1, 2, 3)`.
Catalogue: ht-con-the-zig-zag-category-z-3. -/
theorem zigZag_not_mem :
    SSet.stdSimplex.edge 3 0 1 (by decide) ∉ (SSet.stdSimplex.zigZag.{0}).obj (op ⦋1⦌) ∧
      SSet.stdSimplex.edge 3 2 3 (by decide) ∉ (SSet.stdSimplex.zigZag.{0}).obj (op ⦋1⦌) ∧
      SSet.stdSimplex.edge 3 0 3 (by decide) ∉ (SSet.stdSimplex.zigZag.{0}).obj (op ⦋1⦌) ∧
      SSet.stdSimplex.triangle 1 2 3 (by decide) (by decide) ∉
        (SSet.stdSimplex.zigZag.{0}).obj (op ⦋2⦌) := by
  simp only [SSet.stdSimplex.zigZag, Subfunctor.max_obj, Set.mem_union,
    SSet.stdSimplex.mem_face_iff]
  decide

/-- `Z(3)` has the same vertices as `F(3)`.
Catalogue: ht-con-the-zig-zag-category-z-3. -/
theorem zigZag_vertices :
    ∀ v : Fin 4, SSet.stdSimplex.obj₀Equiv.symm v ∈ (SSet.stdSimplex.zigZag.{0}).obj (op ⦋0⦌) := by
  simp only [SSet.stdSimplex.zigZag, Subfunctor.max_obj, Set.mem_union,
    SSet.stdSimplex.mem_face_iff]
  decide

/-- Isomorphisms of simplicial spaces are Reedy weak equivalences.
Catalogue: ht-def-reedy-model-structure. -/
theorem reedyWeakEquivalences_of_isIso {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SimplicialObject.reedyWeakEquivalences f := by
  intro n
  exact isWeakEquivalence_of_isIso (f.app n)

/-- No map from the empty simplicial space to the point is a Reedy weak equivalence.
Catalogue: ht-def-reedy-model-structure. -/
theorem not_reedyWeakEquivalences_empty_point
    (f : (Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{u} ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj pointSSet.{u}) :
    ¬ SimplicialObject.reedyWeakEquivalences f := by
  intro h
  obtain ⟨k, -⟩ := (h (op ⦋0⦌) emptySSet).1 (𝟙 _)
  exact PEmpty.elim (k.app (op ⦋0⦌) PUnit.unit)

/-- Reedy trivial fibrations are Reedy fibrations.
Catalogue: ht-def-reedy-model-structure. -/
theorem reedyTrivialFibrations_le_reedyFibrations :
    SimplicialObject.reedyTrivialFibrations.{u} ≤ SimplicialObject.reedyFibrations := by
  intro X Y p hp A B i hi
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h⟩ := hp i hi
  exact ⟨h₁, h₂, h₃, h₄, h₅,
    MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h⟩

/-- Isomorphisms of simplicial spaces are Reedy cofibrations.
Catalogue: ht-def-reedy-model-structure. -/
theorem reedyCofibrations_of_isIso {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SimplicialObject.reedyCofibrations f :=
  MorphismProperty.llp_of_isIso _ f

/-- Every discrete simplicial space (each `X_n` a discrete space) is Reedy fibrant.
Catalogue: ht-def-reedy-model-structure. -/
theorem reedyFibrations_discreteSpace (K : SSet.{u}) :
    SimplicialObject.reedyFibrations (terminal.from (SSet.discreteSpace.obj K)) := by
  intro A B i hi
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have hX : ∀ (V : SimplexCategoryᵒᵖ ⥤ Type) [HasWeightedLimit V (SSet.discreteSpace.obj K)],
      IsDiscrete (V.weightedLimObjObj (SSet.discreteSpace.obj K)) := fun V _ =>
    isDiscrete_of_isLimit (limit.isLimit _) fun _ => isDiscrete_const _
  have hY : ∀ (V : SimplexCategoryᵒᵖ ⥤ Type) [HasWeightedLimit V (⊤_ SimplicialObject SSet.{u})],
      IsDiscrete (V.weightedLimObjObj (⊤_ SimplicialObject SSet.{u})) := fun V _ =>
    isDiscrete_of_isLimit (limit.isLimit _) fun _ => isDiscrete_of_isTerminal
      (terminalIsTerminal.isTerminalObj ((evaluation _ _).obj _) _)
  refine rlp_J_of_isDiscrete (hX B) (isDiscrete_of_isLimit (limit.isLimit _) ?_) _
  rintro (_ | _ | _)
  exacts [hY A, hY B, hX A]

/-- `Ḟ(1) ⟶ F(1)` is a weak equivalence in degree `0` (a bijection of two vertices) but not a Reedy
weak equivalence: in degree `1` it is two points into three, separated by the Kan complex on
`Bool`.
Catalogue: ht-def-reedy-model-structure. -/
theorem discreteSpace_boundary_one :
    SSet.IsWeakEquivalence
        ((SSet.discreteSpace.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (op ⦋0⦌)) ∧
      ¬ SimplicialObject.reedyWeakEquivalences
        (SSet.discreteSpace.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) := by
  constructor
  · have : IsIso ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.app (op ⦋0⦌)) := by
      rw [isIso_iff_bijective]
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      rw [SSet.boundary_obj_eq_univ 0 1]
      trivial
    have : IsIso ((Functor.const SimplexCategoryᵒᵖ).map
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.app (op ⦋0⦌))) := inferInstance
    have : IsIso ((SSet.discreteSpace.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app
      (op ⦋0⦌)) := this
    exact isWeakEquivalence_of_isIso _
  · intro h
    let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (by decide)
    let K : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)
    let g : (Bool → Bool) → ((SSet.discreteSpace.obj (Δ[1] : SSet.{u})).obj (op ⦋1⦌) ⟶ K) :=
      fun c => (Functor.const SimplexCategoryᵒᵖ).map
        (TypeCat.ofHom fun s => ULift.up (c (decide (s = e))))
    have hg : (SSet.discreteSpace.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (op ⦋1⦌) ≫
          g id = (SSet.discreteSpace.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (op ⦋1⦌) ≫
          g (fun _ => false) := by
      ext m ⟨s, hs⟩
      change ULift.up (decide (s = e)) = ULift.up false
      rw [decide_eq_false]
      rintro rfl
      obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 hs
      fin_cases j
      exacts [hj ⟨0, rfl⟩, hj ⟨1, rfl⟩]
    have key : ∀ a b, Relation.EqvGen
        (fun a b : (SSet.discreteSpace.obj (Δ[1] : SSet.{u})).obj (op ⦋1⦌) ⟶ K =>
          Nonempty (SSet.Homotopy a b)) a b → a.app (op ⦋0⦌) e = b.app (op ⦋0⦌) e := by
      intro a b hab
      induction hab with
      | rel a b hr => exact (isDiscrete_const _).app_eq_of_homotopy hr.some e
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := key _ _ ((h (op ⦋1⦌) K).2 (g id) (g fun _ => false) (hg ▸ Relation.EqvGen.refl _))
    change ULift.up (decide (e = e)) = ULift.up false at this
    simp at this

section

variable {C : Type*} [Category C]

/-- The vertex of `Δ[0]` at which `{Δ[0], X}` projects to `X_0`. -/
abbrev vertex₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

/-- The section `X_0 ⟶ {Δ[0], X}` of the projection to `X_0`. -/
noncomputable def pointWeightLift (X : SimplicialObject C)
    [HasWeightedLimit (Δ[0] : SSet.{0}) X] :
    X.obj (op ⦋0⦌) ⟶ (Δ[0] : SSet.{0}).weightedLimObjObj X :=
  ((Δ[0] : SSet.{0}).isLimitWeightedLimCone X).lift
    (fun j _ => X.map (SimplexCategory.isTerminalZero.from j.unop).op) (fun _ _ _ f => by
      rw [← X.map_comp]
      exact congrArg X.map (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))

@[reassoc]
lemma pointWeightLift_π (X : SimplicialObject C) [HasWeightedLimit (Δ[0] : SSet.{0}) X] :
    pointWeightLift X ≫ (Δ[0] : SSet.{0}).weightedLimObjObjπ X vertex₀ = 𝟙 _ := by
  refine (Functor.isLimitWeightedLimCone_fac _ _ _ _ _).trans ?_
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 _),
    op_id, X.map_id]

instance (j : SimplexCategoryᵒᵖ) : IsEmpty ((∂Δ[0] : SSet.{0}).obj j) :=
  ⟨fun ⟨_, h⟩ => by
    rw [SSet.boundary_zero] at h
    exact h⟩

/-- The unique map into the weighted limit for the empty weight `∂Δ[0]`. -/
noncomputable def emptyWeightLift (X : SimplicialObject C)
    [HasWeightedLimit (∂Δ[0] : SSet.{0}) X] (T : C) :
    T ⟶ (∂Δ[0] : SSet.{0}).weightedLimObjObj X :=
  ((∂Δ[0] : SSet.{0}).isLimitWeightedLimCone X).lift (fun _ x => isEmptyElim x)
    (fun _ _ x _ => isEmptyElim x)

lemma emptyWeight_hom_ext {X : SimplicialObject C} [HasWeightedLimit (∂Δ[0] : SSet.{0}) X]
    {T : C} (f g : T ⟶ (∂Δ[0] : SSet.{0}).weightedLimObjObj X) : f = g :=
  Functor.weightedLimObjObj.hom_ext fun x => isEmptyElim x

variable {X Y : SimplicialObject C} (p : X ⟶ Y) [HasWeightedLimit (∂Δ[0] : SSet.{0}) X]
  [HasWeightedLimit (∂Δ[0] : SSet.{0}) Y]
  [HasWeightedLimit (Δ[0] : SSet.{0}) Y]
  [HasPullback (Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι Y)
    ((∂Δ[0] : SSet.{0}).weightedLimObjMap p)]

/-- A map into the target of the degree-`0` Leibniz map is a map into `{Δ[0], Y}`. -/
noncomputable def leibnizZeroLift {T : C} (g : T ⟶ (Δ[0] : SSet.{0}).weightedLimObjObj Y) :
    T ⟶ pullback (Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι Y)
      ((∂Δ[0] : SSet.{0}).weightedLimObjMap p) :=
  pullback.lift g (emptyWeightLift X T) (emptyWeight_hom_ext _ _)

@[reassoc]
lemma leibnizZeroLift_fst {T : C} (g : T ⟶ (Δ[0] : SSet.{0}).weightedLimObjObj Y) :
    leibnizZeroLift p g ≫ pullback.fst _ _ = g :=
  pullback.lift_fst _ _ _

lemma leibnizZero_hom_ext {T : C}
    (f g : T ⟶ pullback (Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι Y)
      ((∂Δ[0] : SSet.{0}).weightedLimObjMap p))
    (h : f ≫ pullback.fst _ _ = g ≫ pullback.fst _ _) : f = g :=
  pullback.hom_ext h (emptyWeight_hom_ext _ _)

@[reassoc]
lemma leibnizWeightedLimMap_zero_fst [HasWeightedLimit (Δ[0] : SSet.{0}) X] :
    Functor.leibnizWeightedLimMap (SSet.boundary.{0} 0).ι p ≫ pullback.fst _ _ =
      (Δ[0] : SSet.{0}).weightedLimObjMap p :=
  pullback.lift_fst _ _ _

end

/-- `Δ[1]` is not a Kan complex: the horn `Λ[2, 0]` with faces `0 → 1` and `0 → 0` has no
filler. -/
theorem not_kanComplex_stdSimplex_one : ¬ SSet.KanComplex (Δ[1] : SSet.{u}) := by
  intro h
  rw [SSet.KanComplex.iff] at h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Δ[1]) := fun j _ =>
    if j = 1 then SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) else 𝟙 _
  have key : SSet.stdSimplex.δ (1 : Fin 2) ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) = SSet.stdSimplex.δ 1 ≫ 𝟙
          Δ[1] := by
    rw [Category.comp_id]
    refine (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ ?_)
    ext i
    fin_cases i
    rfl
  have hf : SSet.horn.IsCompatible f := by
    refine (SSet.horn.isCompatible_iff (n := 0) f).2 ?_
    intro j k hj hk hjk
    have e : j = 1 ∧ k = 2 := by revert j k; decide
    obtain ⟨rfl, rfl⟩ := e
    exact key
  obtain ⟨φ, hφ⟩ := h f hf
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective φ
  have h1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 1 (by decide)).trans rfl))
  have h2 : SimplexCategory.δ 2 ≫ g = 𝟙 _ :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 2 (by decide)).trans (SSet.stdSimplex.map_id _).symm))
  have a : g.toOrderHom 1 = 1 := congrArg (fun h => h.toOrderHom 1) h2
  have b : g.toOrderHom 2 = 0 := congrArg (fun h => h.toOrderHom 1) h1
  have := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [a, b] at this
  exact absurd this (by decide)

/-- A retract `K` of the source of a Kan fibration into a subterminal object is a Kan complex. -/
lemma kanComplex_of_rlp {K Z P : SSet.{u}} (L : Z ⟶ P) (hL : J.rlp L)
    (t : ∀ T : SSet.{u}, T ⟶ P) (hP : ∀ {T : SSet.{u}} (f g : T ⟶ P), f = g)
    (s : K ⟶ Z) (r : Z ⟶ K) (hsr : s ≫ r = 𝟙 K) : SSet.KanComplex K := by
  refine (HomotopicalAlgebra.fibration_iff _).2 ?_
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro A B i hi
  have := hL i hi
  refine ⟨fun {a b} _ => ?_⟩
  have sq' : CommSq (a ≫ s) i L (t B) := ⟨hP _ _⟩
  exact ⟨⟨{ l := sq'.lift ≫ r
            fac_left := by rw [sq'.fac_left_assoc, Category.assoc, hsr, Category.comp_id]
            fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Reedy fibrations exclude a map: the constant simplicial space on `Δ[1]` is not Reedy fibrant
(in degree `0` the matching map is `Δ[1] ⟶ *`, and `Δ[1]` is not a Kan complex).
Catalogue: ht-def-reedy-model-structure. -/
theorem not_reedyFibrations_const_stdSimplex_one :
    ¬ SimplicialObject.reedyFibrations
      (terminal.from ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u}))) := by
  intro hp
  obtain ⟨_, _, _, _, _, h⟩ := hp _ (boundary_ι_mem_I 0)
  have hT : ∀ j, IsTerminal ((⊤_ SimplicialObject SSet.{u}).obj j) := fun j =>
    terminalIsTerminal.isTerminalObj ((evaluation _ _).obj j) _
  exact not_kanComplex_stdSimplex_one (kanComplex_of_rlp _ h
    (fun T => leibnizZeroLift _ ((hT _).from T ≫ pointWeightLift _))
    (fun f g => leibnizZero_hom_ext _ f g
      (Functor.weightedLimObjObj.hom_ext fun _ => (hT _).hom_ext _ _))
    (pointWeightLift ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u}))) _
    (pointWeightLift_π ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u}))))

/-- Reedy trivial fibrations exclude a map: `∅ ⟶ *` is not one (in degree `0` its Leibniz map
is `∅ ⟶ *`).
Catalogue: ht-def-reedy-model-structure. -/
theorem not_reedyTrivialFibrations_initial_terminal :
    ¬ SimplicialObject.reedyTrivialFibrations (initial.to (⊤_ (SimplicialObject SSet.{u}))) := by
  intro hp
  obtain ⟨_, _, _, _, _, h⟩ := hp _ (boundary_ι_mem_I 0)
  have hT : ∀ j, IsTerminal ((⊤_ SimplicialObject SSet.{u}).obj j) := fun j =>
    terminalIsTerminal.isTerminalObj ((evaluation _ _).obj j) _
  have hI : IsInitial ((⊥_ SimplicialObject SSet.{u}).obj (op ⦋0⦌)) :=
    initialIsInitial.isInitialObj ((evaluation _ _).obj _) _
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (Functor.leibnizWeightedLimMap _ (initial.to (⊤_ (SimplicialObject SSet.{u}))))
      (leibnizZeroLift _ ((hT _).from _ ≫ pointWeightLift _)) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact PEmpty.elim (((sq.lift ≫ (Δ[0] : SSet.{0}).weightedLimObjObjπ _ vertex₀ ≫
    hI.to emptySSet).app (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0))

/-- Reedy trivial fibrations admit the identity of the terminal simplicial space (every
Leibniz weighted limit map is a map between terminal objects).
Catalogue: ht-def-reedy-model-structure. -/
theorem reedyTrivialFibrations_id_terminal :
    SimplicialObject.reedyTrivialFibrations (𝟙 (⊤_ (SimplicialObject SSet.{u}))) := by
  intro A B i _
  have hT : ∀ j, IsTerminal ((⊤_ SimplicialObject SSet.{u}).obj j) := fun j =>
    terminalIsTerminal.isTerminalObj ((evaluation _ _).obj j) _
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have hW : ∀ (V : SSet.{0}) [HasWeightedLimit V (⊤_ SimplicialObject SSet.{u})] {T : SSet.{u}}
      (f g : T ⟶ V.weightedLimObjObj (⊤_ SimplicialObject SSet.{u})), f = g :=
    fun _ _ _ _ _ => Functor.weightedLimObjObj.hom_ext fun _ => (hT _).hom_ext _ _
  intro _ _ j _
  refine ⟨fun {a b} _ => ⟨⟨{
    l := (B.isLimitWeightedLimCone _).lift (fun _ _ => (hT _).from _)
      (fun _ _ _ _ => (hT _).hom_ext _ _)
    fac_left := hW _ _ _
    fac_right := pullback.hom_ext (hW _ _ _) (hW _ _ _) }⟩⟩⟩

/-- Reedy cofibrations admit a non-isomorphism: `∅ ⟶ F(0)` (a Reedy trivial fibration is
surjective on the points of its degree-`0` space).
Catalogue: ht-def-reedy-model-structure. -/
theorem reedyCofibrations_initial_representableSpace_zero :
    SimplicialObject.reedyCofibrations (initial.to (SSet.representableSpace.{u}.obj ⦋0⦌)) := by
  intro X Y p hp
  obtain ⟨_, _, _, _, _, h⟩ := hp _ (boundary_ι_mem_I 0)
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨fun {a b} _ => ?_⟩
  let e : ∀ Z : SimplicialObject SSet.{u},
      (SSet.representableSpace.obj ⦋0⦌ ⟶ Z) ≃ (Z.obj (op ⦋0⦌)) _⦋0⦌ := fun Z =>
    (discreteHomEquiv Δ[0] Z).trans SSet.yonedaEquiv
  let yv : Δ[0] ⟶ Y.obj (op ⦋0⦌) := SSet.yonedaEquiv.symm (e Y b)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (Functor.leibnizWeightedLimMap _ p) (leibnizZeroLift p (yv ≫ pointWeightLift Y)) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let xv : Δ[0] ⟶ X.obj (op ⦋0⦌) := sq.lift ≫ (Δ[0] : SSet.{0}).weightedLimObjObjπ X vertex₀
  have hxv : xv ≫ p.app _ = yv := by
    simp only [xv, Category.assoc, ← Functor.weightedLimObjMap_π,
      ← leibnizWeightedLimMap_zero_fst_assoc, sq.fac_right_assoc, leibnizZeroLift_fst_assoc,
      pointWeightLift_π, Category.comp_id]
  refine ⟨⟨{ l := (e X).symm (SSet.yonedaEquiv xv),
              fac_left := initialIsInitial.hom_ext _ _,
              fac_right := (e Y).injective ?_ }⟩⟩
  change (p.app _).app _ (e X ((e X).symm (SSet.yonedaEquiv xv))) = e Y b
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp, hxv, Equiv.apply_symm_apply]

section
open MonoidalClosed.FunctorCategory

/-- The unit arrow `∅ ⟶ *` of simplicial spaces. -/
noncomputable abbrev unitArrow : Arrow (SimplicialObject SSet.{0}) :=
  Arrow.mk (initialIsInitial.to (⊤_ (SimplicialObject SSet.{0})))

/-- All maps cofibrations, weak equivalences the arrows isomorphic to `∅ ⟶ *`: not compatible,
since `(𝟙 ∅) □ (∅ ⟶ *) ≅ 𝟙 ∅` although `∅ ⟶ *` is a weak equivalence.
Catalogue: ht-def-pushout-product-axiom. -/
theorem not_pushoutProductAxiom_unit :
    ¬ SimplicialObject.PushoutProductAxiom ⊤ (fun _ _ f => Nonempty (Arrow.mk f ≅ unitArrow)) := by
  intro h
  obtain ⟨-, hw⟩ := h (Arrow.mk (𝟙 (⊥_ (SimplicialObject SSet.{0})))) unitArrow trivial trivial
  obtain ⟨e⟩ := hw (Or.inr ⟨Iso.refl _⟩)
  have e' : Arrow.mk (𝟙 (⊥_ (SimplicialObject SSet.{0}))) ≅ unitArrow :=
    (MonoidalCategory.Arrow.PushoutProduct.isInitialIsTerminalIso _ initialIsInitial
      terminalIsTerminal).symm ≪≫ e
  exact PEmpty.elim (((terminal.from ((Functor.const SimplexCategoryᵒᵖ).obj pointSSet.{0}) ≫
    e'.inv.right ≫ initial.to ((Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{0})).app
      (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit)

/-- The arrows isomorphic to the unit `∅ ⟶ *`, as cofibrations and weak equivalences, satisfy the
axiom: `(∅ ⟶ *) □ (∅ ⟶ *) ≅ (∅ ⟶ *)`.
Catalogue: ht-def-pushout-product-axiom. -/
theorem pushoutProductAxiom_unit :
    SimplicialObject.PushoutProductAxiom (fun _ _ f => Nonempty (Arrow.mk f ≅ unitArrow))
      (fun _ _ f => Nonempty (Arrow.mk f ≅ unitArrow)) := by
  rintro i j ⟨ei⟩ ⟨ej⟩
  have e : Arrow.mk (i □ j).hom ≅ unitArrow :=
    (MonoidalCategory.Arrow.pushoutProduct.mapIso ei).app j ≪≫
      (MonoidalCategory.Arrow.pushoutProduct.obj unitArrow).mapIso ej ≪≫
      MonoidalCategory.Arrow.PushoutProduct.isInitialIsTerminalIso _ initialIsInitial
        terminalIsTerminal
  exact ⟨⟨e⟩, fun _ => ⟨e⟩⟩

end

/-- The empty simplicial space is not a `Δ`-space (`X_0 = ∅` is not weakly contractible).
Catalogue: ht-def-space-segal. -/
theorem not_isDeltaSpace_empty :
    ¬ SimplicialObject.IsDeltaSpace ((Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{u}) := by
  intro h
  obtain ⟨k, -⟩ := (h 0 emptySSet).1 (𝟙 _)
  exact PEmpty.elim ((Pi.lift (P := pointSSet.{u})
    (f := fun _ : Fin 0 => ((Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{u}).obj (op ⦋1⦌))
    (fun i => Fin.elim0 i) ≫ k).app (op ⦋0⦌) PUnit.unit)

/-- The terminal simplicial space (a model of the loop space of a point) is a `Δ`-space.
Catalogue: ht-def-space-segal. -/
theorem isDeltaSpace_terminal : SimplicialObject.IsDeltaSpace (⊤_ (SimplicialObject SSet.{u})) := by
  intro n
  have hT : ∀ m, IsTerminal ((⊤_ (SimplicialObject SSet.{u})).obj m) := fun m =>
    terminalIsTerminal.isTerminalObj ((evaluation _ _).obj m) _
  have : IsIso (Pi.lift fun i : Fin n =>
      (⊤_ (SimplicialObject SSet.{u})).map (SimplexCategory.mkOfSucc i).op) :=
    ⟨⟨(hT _).from _, (hT _).hom_ext _ _, Pi.hom_ext _ _ fun _ => (hT _).hom_ext _ _⟩⟩
  exact isWeakEquivalence_of_isIso _

/-- At a discrete monoid: the nerve of a monoid `M`, as a discrete simplicial space, is a
`Δ`-space (each comparison map is an isomorphism, by the strict Segal property of the nerve).
Catalogue: ht-def-space-segal. -/
theorem isDeltaSpace_discreteSpace_nerve (M : Type u) [Monoid M] :
    SimplicialObject.IsDeltaSpace (SSet.discreteSpace.obj (nerve (SingleObj M))) := by
  intro n
  let N := nerve (SingleObj M)
  have hsub : ∀ p q : N _⦋0⦌, p = q := fun p q => ComposableArrows.ext₀ rfl
  let sx := CategoryTheory.Nerve.strictSegal (SingleObj M)
  have hb : ∀ m, Function.Bijective fun (x : ((SSet.discreteSpace.obj N).obj (op ⦋n⦌)).obj m)
      (i : Fin n) => ((SSet.discreteSpace.obj N).map (SimplexCategory.mkOfSucc i).op).app m x := by
    intro m
    refine ⟨fun x y hxy => ?_, fun a => ?_⟩
    · have hs : N.spine n x = N.spine n y :=
        SSet.Path.ext (funext fun _ => hsub _ _) (funext fun i => congr_fun hxy i)
      have := congr_arg sx.spineToSimplex hs
      exact (congr_fun (sx.spineToSimplex_spine n) x).symm.trans
        (this.trans (congr_fun (sx.spineToSimplex_spine n) y))
    · let v : N _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star M)
      let path : N.Path n :=
        { vertex := fun _ => v
          arrow := a
          arrow_src := fun _ => hsub _ _
          arrow_tgt := fun _ => hsub _ _ }
      refine ⟨sx.spineToSimplex path, funext fun i => ?_⟩
      exact congr_arg (fun q : N.Path n => q.arrow i) (congr_fun (sx.spine_spineToSimplex n) path)
  have := isIso_piLift_of_bijective _ hb
  exact isWeakEquivalence_of_isIso _

/-- Outer-constant (Rezk p. 33): `diag′` of the constant object `[m] ↦ W` is `W`.
Catalogue: ht-con-diag-the-prolongation-of-the-diagonal-functor. -/
theorem diagPrime_outerConst (W : SimplicialObject SSet.{u}) :
    SimplicialObject.diagPrime.obj ((Functor.const SimplexCategoryᵒᵖ).obj W) = W :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    ext k x
    simp [SimplicialObject.diagPrime, flipFunctor]; rfl)

/-- Inner-constant: `diag′` of `[m] ↦ const(Y_m)` is the constant simplicial space on the
diagonal `diag Y`, since `(diag′ W)_n = diag([m] ↦ W(m)_n)`.
Catalogue: ht-con-diag-the-prolongation-of-the-diagonal-functor. -/
theorem diagPrime_innerConst (Y : SimplicialObject SSet.{u}) :
    SimplicialObject.diagPrime.obj (Y ⋙ Functor.const SimplexCategoryᵒᵖ) =
      (Functor.const SimplexCategoryᵒᵖ).obj (SSet.diagonal Y) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    ext k x
    simp [SimplicialObject.diagPrime, flipFunctor]; rfl)

end RezkBasicSanity
