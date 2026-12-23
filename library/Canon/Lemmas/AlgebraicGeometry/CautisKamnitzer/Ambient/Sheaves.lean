/-
The sheaves of the kernels under a change of the ambient space.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Ambient.Charts
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.IsoTransport.Subquotient

/-!
# The kernel sheaves in a larger ambient space

Under the isomorphisms of the varieties `Y_n` in blocks of lengths `N ≤ M` the ideals of the
correspondences, the line bundles and hence the sheaves of caps, cups, crossings and the diagonal
correspond.

## Main results

* `CautisKamnitzer.capSheafAmbientIso`, `cupSheafAmbientIso`, `crossingSheafAmbientIso`,
  `twistedCrossingSheafAmbientIso`, `diagonalSheafAmbientIso`
-/

open AlgebraicGeometry GradedRingDiagram CategoryTheory

open scoped TensorProduct

noncomputable section

namespace CautisKamnitzer

open Chain
open GradedRingDiagram.Map.IsReindexing (forgetVec fillVec forgetVec_fillVec)

variable {N M n a b : ℕ} (h : N ≤ M) (hN : n ≤ N) (hM : n ≤ M) (d : ℤ) (w : Fin 2 → ℤ)

theorem isReindexing_ambientMap : (ambientMap h hN hM d w).IsReindexing where
  bijective_app := bijective_ambientMap_app h hN hM d w
  bijective_base := Function.bijective_id
  le_of_base_le h := h

/-- The coordinates of the smaller space among those of the larger. -/
def ambientEmb : Fin 2 × Fin N ↪ Fin 2 × Fin M :=
  (Function.Embedding.refl _).prodMap (Fin.castLEEmb h)

theorem ambientEmb_apply (p : Fin 2 × Fin N) : ambientEmb h p = ambientIndex h p :=
  rfl

/-- The members of the universal chains. -/
theorem comp_mem_member_ambient {U : ChartSet n} {k : ℕ} {v : Fin 2 × Fin M → chartOverlap hM U}
    (hv : v ∈ (chartChain hM U).member k) :
    ambientAlgEquiv h hN hM U ∘ v ∈
      ((chartChain hN U).member k).map (coordExtend (chartOverlap hN U) N M) := by
  rw [← member_extend h, ← map_ambientAlgEquiv h hN hM U, member_map]
  exact Submodule.comp_mem_coordMap (f := (ambientAlgEquiv h hN hM U).toAlgHom.toRingHom) hv

theorem symm_comp_mem_member {U : ChartSet n} {k : ℕ} {v : Fin 2 × Fin M → chartOverlap hN U}
    (hv : v ∈ ((chartChain hN U).member k).map (coordExtend (chartOverlap hN U) N M)) :
    (ambientAlgEquiv h hN hM U).symm ∘ v ∈ (chartChain hM U).member k := by
  rw [← member_extend h, ← map_ambientAlgEquiv h hN hM U] at hv
  have hid : (ambientAlgEquiv h hN hM U).symm.toAlgHom.toRingHom.comp
      (ambientAlgEquiv h hN hM U).toAlgHom.toRingHom = RingHom.id _ :=
    RingHom.ext fun x => (ambientAlgEquiv h hN hM U).symm_apply_apply x
  have := Submodule.comp_mem_coordMap
    (f := (ambientAlgEquiv h hN hM U).symm.toAlgHom.toRingHom) hv
  rwa [← member_map, Chain.map_map, hid, Chain.map_id] at this

/-- The line bundles correspond. -/
theorem corresponds_lineData (i : Fin n) :
    (isReindexing_ambientMap h hN hM d w).Corresponds (ambientEmb h)
      (lineData hN d w i) (lineData hM d w i) := by
  let hφ := isReindexing_ambientMap h hN hM d w
  have fill_eq (U : ChartSet n) (v : Fin 2 × Fin N → chartOverlap hN U) :
      fillVec hφ (ambientEmb h) U v =
        (ambientAlgEquiv h hN hM U).symm ∘ coordExtend (chartOverlap hN U) N M v := by
    funext p
    by_cases hp : ∃ q, ambientEmb h q = p
    · obtain ⟨q, rfl⟩ := hp
      refine (GradedRingDiagram.Map.IsReindexing.fillVec_apply hφ _ U v q).trans ?_
      refine (hφ.bijective_app U).1 ?_
      refine ((ambientMap h hN hM d w).appEquiv hφ.bijective_app U).apply_symm_apply (v q) |>.trans ?_
      exact ((congrArg (ambientAlgEquiv h hN hM U) (congrArg (ambientAlgEquiv h hN hM U).symm
        (coordExtend_ambientIndex h v q))).trans
          ((ambientAlgEquiv h hN hM U).apply_symm_apply (v q))).symm
    · refine (GradedRingDiagram.Map.IsReindexing.fillVec_of_notMem hφ _ U v hp).trans ?_
      obtain ⟨c, j⟩ := p
      rw [Function.comp_apply, coordExtend_apply, dif_neg fun hj => hp ⟨(c, ⟨j, hj⟩), rfl⟩,
        map_zero]
      rfl
  have forget_eq (U : ChartSet n) (k : ℕ) (v : Fin 2 × Fin M → chartOverlap hM U)
      (hv : v ∈ (chartChain hM U).member k) :
      forgetVec (ambientMap h hN hM d w) (ambientEmb h) U v ∈ (chartChain hN U).member k ∧
        fillVec hφ (ambientEmb h) U (forgetVec (ambientMap h hN hM d w) (ambientEmb h) U v) = v := by
    obtain ⟨u, hu, e⟩ := comp_mem_member_ambient h hN hM hv
    have hu' : forgetVec (ambientMap h hN hM d w) (ambientEmb h) U v = u :=
      funext fun q => (congrFun e (ambientIndex h q)).symm.trans (coordExtend_ambientIndex h u q)
    refine ⟨hu' ▸ hu, ?_⟩
    rw [hu', fill_eq, e]
    exact funext fun p => (ambientAlgEquiv h hN hM U).symm_apply_apply (v p)
  exact
    { exp_eq := fun _ => rfl
      forget_num := fun U v hv => (forget_eq U _ v hv).1
      forget_den := fun U v hv => (forget_eq U _ v hv).1
      fill_num := fun U v hv => fill_eq U v ▸ symm_comp_mem_member h hN hM ⟨v, hv, rfl⟩
      fill_den := fun U v hv => fill_eq U v ▸ symm_comp_mem_member h hN hM ⟨v, hv, rfl⟩
      sub_fill_mem := fun U v hv => by
        rw [(forget_eq U _ v hv).2, sub_self]
        exact zero_mem _ }

/-- A form vanishes on a member exactly when its part in the smaller space does. -/
theorem mem_annihilatorVectors_ambient_iff (U : ChartSet n) (k : ℕ)
    (c : Fin 2 × Fin M → chartOverlap hM U) :
    c ∈ annihilatorVectors ((chartChain hM U).member k) ↔
      (fun q => ambientAlgEquiv h hN hM U (c (ambientIndex h q))) ∈
        annihilatorVectors ((chartChain hN U).member k) := by
  have hsum (u : Fin 2 × Fin N → chartOverlap hN U) :
      ∑ p, ambientAlgEquiv h hN hM U (c p) * coordExtend (chartOverlap hN U) N M u p =
        ∑ q, ambientAlgEquiv h hN hM U (c (ambientIndex h q)) * u q := by
    refine (Fintype.sum_of_injective (ambientEmb h) (ambientEmb h).injective _ _
      (fun p hp => ?_) fun q => ?_).symm
    · obtain ⟨b, j⟩ := p
      rw [coordExtend_apply, dif_neg fun hj => hp ⟨(b, ⟨j, hj⟩), rfl⟩, mul_zero]
    · rw [ambientEmb_apply, coordExtend_ambientIndex]
  constructor
  · intro hc u hu
    rw [← hsum]
    have := hc _ (symm_comp_mem_member h hN hM ⟨u, hu, rfl⟩)
    simpa using congrArg (ambientAlgEquiv h hN hM U) this
  · intro hc v hv
    obtain ⟨u, hu, e⟩ := comp_mem_member_ambient h hN hM hv
    refine (ambientAlgEquiv h hN hM U).injective ?_
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) ((hsum u).trans (hc u hu))
    rw [map_mul, congrFun e p]
    rfl

/-- The dual line bundles correspond. -/
theorem corresponds_dualLineData (i : Fin n) :
    (isReindexing_ambientMap h hN hM d w).Corresponds (ambientEmb h)
      (dualLineData hN d w i) (dualLineData hM d w i) := by
  let hφ := isReindexing_ambientMap h hN hM d w
  have iff' (U : ChartSet n) (k : ℕ) (c : Fin 2 × Fin M → chartOverlap hM U) :
      c ∈ annihilatorVectors ((chartChain hM U).member k) ↔
        forgetVec (ambientMap h hN hM d w) (ambientEmb h) U c ∈
          annihilatorVectors ((chartChain hN U).member k) :=
    mem_annihilatorVectors_ambient_iff h hN hM U k c
  exact
    { exp_eq := fun _ => rfl
      forget_num := fun U v hv => (iff' U _ v).1 hv
      forget_den := fun U v hv => (iff' U _ v).1 hv
      fill_num := fun U v hv =>
        (iff' U _ _).2 ((forgetVec_fillVec hφ (ambientEmb h) U v).symm ▸ hv)
      fill_den := fun U v hv =>
        (iff' U _ _).2 ((forgetVec_fillVec hφ (ambientEmb h) U v).symm ▸ hv)
      sub_fill_mem := fun U v _ => (iff' U _ _).2 <| by
        have hz : forgetVec (ambientMap h hN hM d w) (ambientEmb h) U
            (v - fillVec hφ (ambientEmb h) U
              (forgetVec (ambientMap h hN hM d w) (ambientEmb h) U v)) = 0 :=
          funext fun q => (map_sub _ _ _).trans (sub_eq_zero.2
            (congrFun (forgetVec_fillVec hφ (ambientEmb h) U
              (forgetVec (ambientMap h hN hM d w) (ambientEmb h) U v)) q).symm)
        exact hz ▸ zero_mem _ }

variable (haN : a ≤ N) (haM : a ≤ M) (hbN : b ≤ N) (hbM : b ≤ M)

/-- The map of a product of two varieties. -/
abbrev ambientPairMap :
    GradedRingDiagram.Map ((chartDiagram haN d w).prod (chartDiagram hbN d w))
      ((chartDiagram haM d w).prod (chartDiagram hbM d w)) :=
  GradedRingDiagram.Map.prodMap (ambientMap h haN haM d w) (ambientMap h hbN hbM d w)

theorem isReindexing_ambientPairMap :
    (ambientPairMap h d w haN haM hbN hbM).IsReindexing :=
  (isReindexing_ambientMap h haN haM d w).prodMap (isReindexing_ambientMap h hbN hbM d w)

theorem ambientPairMap_app (U : ChartSet a × ChartSet b)
    (y : chartOverlap haM U.1 ⊗[ℂ] chartOverlap hbM U.2) :
    (ambientPairMap h d w haN haM hbN hbM).app U y =
      Algebra.TensorProduct.congr (ambientAlgEquiv h haN haM U.1) (ambientAlgEquiv h hbN hbM U.2)
        y := by
  have key : ((ambientPairMap h d w haN haM hbN hbM).app U).toLinearMap =
      (Algebra.TensorProduct.congr (ambientAlgEquiv h haN haM U.1)
        (ambientAlgEquiv h hbN hbM U.2)).toLinearMap :=
    TensorProduct.ext' fun p q => GradedRingDiagram.Map.prodMap_app_tmul
      (ambientMap h haN haM d w) (ambientMap h hbN hbM d w) U p q
  exact LinearMap.congr_fun key y

/-- **The ideals of corresponding relations correspond.** -/
theorem mem_locusIdeal_ambient_iff {Rel : ChainRelation M a M b} {Rel' : ChainRelation N a N b}
    (hRel : ∀ (A : Type) [CommRing A] (K : Chain A N a) (L : Chain A N b),
      Rel A (K.extend h) (L.extend h) ↔ Rel' A K L)
    (U : ChartSet a × ChartSet b) (x : chartOverlap haM U.1 ⊗[ℂ] chartOverlap hbM U.2) :
    (ambientPairMap h d w haN haM hbN hbM).app U x ∈ locusIdeal haN hbN Rel' U ↔
      x ∈ locusIdeal haM hbM Rel U := by
  let e₁ := ambientAlgEquiv h haN haM U.1
  let e₂ := ambientAlgEquiv h hbN hbM U.2
  let e := Algebra.TensorProduct.congr e₁ e₂
  have happ := ambientPairMap_app h d w haN haM hbN hbM U
  have chains : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (φ : chartOverlap haN U.1 ⊗[ℂ] chartOverlap hbN U.2 →ₐ[ℂ] A),
      (chartChain haM U.1).map ((φ.comp e.toAlgHom).comp
          Algebra.TensorProduct.includeLeft).toRingHom =
        ((chartChain haN U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom).extend h ∧
      (chartChain hbM U.2).map ((φ.comp e.toAlgHom).comp
          Algebra.TensorProduct.includeRight).toRingHom =
        ((chartChain hbN U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom).extend
          h := by
    intro A _ _ φ
    have h₁ : (φ.comp e.toAlgHom).comp Algebra.TensorProduct.includeLeft =
        (φ.comp Algebra.TensorProduct.includeLeft).comp e₁.toAlgHom :=
      AlgHom.ext fun p => by simp [e]
    have h₂ : (φ.comp e.toAlgHom).comp Algebra.TensorProduct.includeRight =
        (φ.comp Algebra.TensorProduct.includeRight).comp e₂.toAlgHom :=
      AlgHom.ext fun p => by simp [e]
    rw [h₁, h₂]
    constructor
    · refine ((chartChain haM U.1).map_map e₁.toAlgHom.toRingHom
        (φ.comp Algebra.TensorProduct.includeLeft).toRingHom).symm.trans ?_
      rw [map_ambientAlgEquiv, map_extend]
    · refine ((chartChain hbM U.2).map_map e₂.toAlgHom.toRingHom
        (φ.comp Algebra.TensorProduct.includeRight).toRingHom).symm.trans ?_
      rw [map_ambientAlgEquiv, map_extend]
  rw [happ x]
  constructor
  · intro hx A _ _ φ hφ
    obtain ⟨φ', rfl⟩ : ∃ φ' : chartOverlap haN U.1 ⊗[ℂ] chartOverlap hbN U.2 →ₐ[ℂ] A,
        φ'.comp e.toAlgHom = φ :=
      ⟨φ.comp e.symm.toAlgHom, AlgHom.ext fun y => congrArg φ (e.symm_apply_apply y)⟩
    rw [(chains A φ').1, (chains A φ').2] at hφ
    exact hx A φ' ((hRel A _ _).1 hφ)
  · intro hx A _ _ φ hφ
    refine hx A (φ.comp e.toAlgHom) ?_
    rw [(chains A φ).1, (chains A φ).2]
    exact (hRel A _ _).2 hφ

/-- Structure sheaves correspond. -/
theorem corresponds_unit {P' P : Type} [Preorder P'] [Preorder P] {X' : GradedRingDiagram P'}
    {X : GradedRingDiagram P} {φ : GradedRingDiagram.Map X' X} (hφ : φ.IsReindexing) :
    hφ.Corresponds (Function.Embedding.refl PUnit) (Subquotient.unit X') (Subquotient.unit X) where
  exp_eq _ := rfl
  forget_num _ _ _ := Submodule.mem_top
  fill_num _ _ _ := Submodule.mem_top
  forget_den U v hv := by
    rw [(Submodule.mem_bot _).1 hv, GradedRingDiagram.Map.IsReindexing.forgetVec_zero]
    exact zero_mem _
  fill_den U v hv := by
    rw [(Submodule.mem_bot _).1 hv, GradedRingDiagram.Map.IsReindexing.fillVec_zero]
    exact zero_mem _
  sub_fill_mem U v _ := by
    refine (Submodule.mem_bot _).2 (funext fun i => sub_eq_zero.2 ?_)
    refine ((GradedRingDiagram.Map.IsReindexing.fillVec_apply hφ (Function.Embedding.refl PUnit)
      U _ i).trans ?_).symm
    exact (φ.appEquiv hφ.bijective_app U).symm_apply_apply (v i)

variable (ha₂N : a + 2 ≤ N) (ha₂M : a + 2 ≤ M) (i : Fin (a + 1))

/-- **The sheaves of caps correspond.** -/
def capSheafAmbientIso :
    capSheaf haN d w ha₂N i ≅
      (isReindexing_ambientPairMap h d w haN haM ha₂N ha₂M).restriction.obj
        (capSheaf haM d w ha₂M i) :=
  (((corresponds_lineData h ha₂N ha₂M d w i.castSucc).pullback
    (hφ := isReindexing_ambientPairMap h d w haN haM ha₂N ha₂M)
    (GradedRingDiagram.Map.snd _ _) (GradedRingDiagram.Map.snd _ _)
    (GradedRingDiagram.Map.prodMap_comp_snd _ _)).restrictTo
      (mem_locusIdeal_ambient_iff h d w haN haM ha₂N ha₂M
        fun _ _ K L => capRel_extend_iff h ha₂N i K L)).toModuleIso

/-- **The sheaves of cups correspond.** -/
def cupSheafAmbientIso :
    cupSheaf haN d w ha₂N i ≅
      (isReindexing_ambientPairMap h d w ha₂N ha₂M haN haM).restriction.obj
        (cupSheaf haM d w ha₂M i) :=
  (((corresponds_dualLineData h ha₂N ha₂M d w i.succ).pullback
    (hφ := isReindexing_ambientPairMap h d w ha₂N ha₂M haN haM)
    (GradedRingDiagram.Map.fst _ _) (GradedRingDiagram.Map.fst _ _)
    (GradedRingDiagram.Map.prodMap_comp_fst _ _)).restrictTo
      (mem_locusIdeal_ambient_iff h d w ha₂N ha₂M haN haM
        fun _ _ L K => capRel_extend_iff h ha₂N i K L)).toModuleIso

/-- **The sheaves of crossings correspond.** -/
def crossingSheafAmbientIso :
    crossingSheaf d w ha₂N i ≅
      (isReindexing_ambientPairMap h d w ha₂N ha₂M ha₂N ha₂M).restriction.obj
        (crossingSheaf d w ha₂M i) :=
  ((corresponds_unit (isReindexing_ambientPairMap h d w ha₂N ha₂M ha₂N ha₂M)).restrictTo
    (mem_locusIdeal_ambient_iff h d w ha₂N ha₂M ha₂N ha₂M
      fun _ _ L L' => crossRel_extend_iff h i L L')).toModuleIso

/-- **The twisted sheaves of crossings correspond.** -/
def twistedCrossingSheafAmbientIso :
    twistedCrossingSheaf d w ha₂N i ≅
      (isReindexing_ambientPairMap h d w ha₂N ha₂M ha₂N ha₂M).restriction.obj
        (twistedCrossingSheaf d w ha₂M i) :=
  ((((corresponds_dualLineData h ha₂N ha₂M d w i.succ).pullback
    (hφ := isReindexing_ambientPairMap h d w ha₂N ha₂M ha₂N ha₂M)
    (GradedRingDiagram.Map.fst _ _) (GradedRingDiagram.Map.fst _ _)
    (GradedRingDiagram.Map.prodMap_comp_fst _ _)).tensor
      ((corresponds_lineData h ha₂N ha₂M d w i.castSucc).pullback
        (GradedRingDiagram.Map.snd _ _) (GradedRingDiagram.Map.snd _ _)
        (GradedRingDiagram.Map.prodMap_comp_snd _ _))).restrictTo
      (mem_locusIdeal_ambient_iff h d w ha₂N ha₂M ha₂N ha₂M
        fun _ _ L L' => crossRel_extend_iff h i L L')).toModuleIso

/-- **The sheaves of the diagonals correspond.** -/
def diagonalSheafAmbientIso :
    diagonalSheaf hN d w ≅
      (isReindexing_ambientPairMap h d w hN hM hN hM).restriction.obj (diagonalSheaf hM d w) :=
  ((corresponds_unit (isReindexing_ambientPairMap h d w hN hM hN hM)).restrictTo
    (mem_locusIdeal_ambient_iff h d w hN hM hN hM
      fun _ _ _ _ => (Chain.extend_injective h).eq_iff)).toModuleIso

end CautisKamnitzer

end
