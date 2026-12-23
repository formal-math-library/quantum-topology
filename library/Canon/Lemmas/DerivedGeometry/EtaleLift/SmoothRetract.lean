import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Smooth maps of animated algebras are closed under retracts

A map `A → C` that is a retract under `A` of a smooth map `A → B` in the homotopy category is
smooth: its ring of components is a retract of that of `B`, and so is the map that tests base
change of each homotopy group.

## Main results

* `Algebra.Smooth.of_retract`, `LinearMap.IsSemilinearBaseChange.of_retract`.
* `DerivedGeometry.animatedAlgebras.IsSmooth.of_retract`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open scoped TensorProduct

namespace Algebra.Smooth

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- A retract of a smooth algebra is smooth. -/
theorem of_retract [Algebra.Smooth R A] (i : B →ₐ[R] A) (ρ : A →ₐ[R] B)
    (h : ρ.comp i = AlgHom.id R B) : Algebra.Smooth R B := by
  have hρi : ∀ b, ρ (i b) = b := fun b => AlgHom.congr_fun h b
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R A).out
  classical
  have hker : (RingHom.ker ρ.toRingHom).FG := by
    refine ⟨s.image fun a => a - i (ρ a), le_antisymm (Ideal.span_le.2 ?_) fun a ha => ?_⟩
    · intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact RingHom.mem_ker.2 ((map_sub ρ a _).trans (sub_eq_zero.2 (hρi _).symm))
    · let I : Ideal A := Ideal.span (s.image fun a => a - i (ρ a) : Finset A)
      have hq : (Ideal.Quotient.mkₐ R I).comp (i.comp ρ) = Ideal.Quotient.mkₐ R I :=
        AlgHom.ext_of_adjoin_eq_top hs fun a ha => by
          have hm : a - i (ρ a) ∈ I :=
            Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, Finset.mem_coe.1 ha, rfl⟩))
          show Ideal.Quotient.mk I (i (ρ a)) = Ideal.Quotient.mk I a
          exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hm).symm
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      refine (AlgHom.congr_fun hq a).symm.trans ?_
      show Ideal.Quotient.mk I (i (ρ a)) = 0
      rw [show ρ a = 0 from ha, map_zero, map_zero]
  refine { formallySmooth := Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ I hI g => ?_
           finitePresentation := Algebra.FinitePresentation.of_surjective
             (fun b => ⟨i b, hρi b⟩) hker }
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.comp_surjective R A I hI (g.comp ρ)
  refine ⟨l.comp i, ?_⟩
  show (Ideal.Quotient.mkₐ R I).comp (l.comp i) = g
  rw [← AlgHom.comp_assoc, show (Ideal.Quotient.mkₐ R I).comp l = g.comp ρ from hl,
    AlgHom.comp_assoc, h, AlgHom.comp_id]

end Algebra.Smooth

namespace LinearMap

/-- A base change is inherited by a retract. -/
theorem IsSemilinearBaseChange.of_retract {R S T U M N P Q : Type*} [CommRing R] [CommRing S]
    [CommRing T] [CommRing U] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module T P] [AddCommGroup Q] [Module U Q] {φ : R →+* S} {ψ : R →+* T}
    {r : S →+* T} {s : T →+* U} {g : M →ₛₗ[φ] N} {g' : M →ₛₗ[ψ] P} (hb : g'.IsSemilinearBaseChange)
    (hψ : r.comp φ = ψ) (hsr : Function.Bijective fun a => s (r a)) (ρ : N →ₛₗ[r] P)
    (σ : P →ₛₗ[s] Q) (hσρ : Function.Bijective fun x => σ (ρ x)) (hg : ∀ m, ρ (g m) = g' m) :
    g.IsSemilinearBaseChange := by
  let φ' := φ.toAlgebra
  let ψ' := ψ.toAlgebra
  let : Algebra R U := (s.comp ψ).toAlgebra
  have := (isSemilinearBaseChange_iff g').1 hb
  let r' : S →ₐ[R] T := { toRingHom := r, commutes' := fun a => RingHom.congr_fun hψ a }
  let s' : T →ₐ[R] U := { toRingHom := s, commutes' := fun _ => rfl }
  let T₁ : S ⊗[R] M →ₗ[R] T ⊗[R] M := LinearMap.rTensor M r'.toLinearMap
  let T₂ : T ⊗[R] M →ₗ[R] U ⊗[R] M := LinearMap.rTensor M s'.toLinearMap
  have h₁ : ∀ x, g'.tensorLift (T₁ x) = ρ (g.tensorLift x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      show r a • g' m = ρ (a • g m)
      rw [ρ.map_smulₛₗ, hg]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hT : Function.Bijective fun x => T₂ (T₁ x) := by
    let e : S ≃ₗ[R] U := LinearEquiv.ofBijective (s'.toLinearMap ∘ₗ r'.toLinearMap) hsr
    have he : ∀ x, T₂ (T₁ x) = LinearEquiv.rTensor M e x := fun x =>
      (LinearMap.congr_fun (LinearMap.rTensor_comp M s'.toLinearMap r'.toLinearMap) x).symm
    rw [funext he]
    exact (LinearEquiv.rTensor M e).bijective
  let g'' : M →ₛₗ[s.comp ψ] Q :=
    haveI : RingHomCompTriple ψ s (s.comp ψ) := ⟨rfl⟩
    σ.comp g'
  have h₂ : ∀ y, g''.tensorLift (T₂ y) = σ (g'.tensorLift y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      show s a • σ (g' m) = σ (a • g' m)
      rw [σ.map_smulₛₗ]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine (isSemilinearBaseChange_iff g).2 ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    fun n => ?_⟩
  · have h0 : T₁ x = 0 :=
      (injective_iff_map_eq_zero _).1 this.1 _ ((h₁ x).trans (by rw [hx, map_zero]))
    exact hT.1 (by simp [h0])
  · obtain ⟨y, hy⟩ := this.2 (ρ n)
    obtain ⟨x, hx⟩ := hT.2 (T₂ y)
    refine ⟨x, hσρ.1 ?_⟩
    show σ (ρ (g.tensorLift x)) = σ (ρ n)
    rw [← h₁, ← hy, ← h₂, ← h₂]
    exact congrArg g''.tensorLift hx

end LinearMap

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- Homotopy groups are functorial along a simplex. -/
theorem homotopyGroupMap_trans {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m) (n : ℕ)
    {i j l : Fin (m.unop.len + 1)} (h : i ≤ j) (h' : j ≤ l) (x : homotopyGroup n σ i) :
    homotopyGroupMap n σ h' (homotopyGroupMap n σ h x) = homotopyGroupMap n σ (h.trans h') x :=
  Subtype.ext (congrArg (·.hom x.1)
    ((sphereClasses n σ).map_comp (homOfLE h) (homOfLE h'))).symm

/-- The arrow of a face of a simplex that is invertible is an isomorphism in every category to
whose nerve the simplicial set maps. -/
theorem isIso_map_of_isInvertibleEdge_face {C : Type (u + 1)} [Category.{u} C]
    {X : SSet.{u + 1}} (G : X ⟶ nerve C) {m : SimplexCategoryᵒᵖ} (σ : X.obj m)
    (θ : m ⟶ op ⦋1⦌) {i j : Fin (m.unop.len + 1)} (hi : θ.unop.toOrderHom (0 : Fin 2) = i)
    (hj : θ.unop.toOrderHom (1 : Fin 2) = j) (h : i ≤ j) {x y : X _⦋0⦌} {e : SSet.Edge x y}
    (he : X.map θ σ = e.edge) (hinv : InfinityCat.IsInvertibleEdge e) :
    IsIso ((show ComposableArrows C m.unop.len from G.app m σ).map (homOfLE h)) := by
  subst hi hj
  have := isIso_map'_of_isInvertibleEdge (e.map G) (hinv.map G)
  have hn : G.app (op ⦋1⦌) e.edge = (nerve C).map θ (G.app m σ) := by
    rw [← he]
    exact NatTrans.naturality_apply G θ σ
  change IsIso ((show ComposableArrows C 1 from G.app (op ⦋1⦌) e.edge).map
    (homOfLE (Fin.zero_le (1 : Fin 2)))) at this
  rw [hn] at this
  exact this

/-- Where components and classes of spheres map isomorphically, so do homotopy groups. -/
theorem bijective_homotopyGroupMap_of_isIso {m : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) (n : ℕ) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    [IsIso ((piZeroChain σ).map (homOfLE h))] [IsIso ((sphereClasses n σ).map (homOfLE h))] :
    Function.Bijective (homotopyGroupMap n σ h) := by
  have hS := ConcreteCategory.bijective_of_isIso ((sphereClasses n σ).map (homOfLE h))
  have hP := ConcreteCategory.bijective_of_isIso ((piZeroChain σ).map (homOfLE h))
  refine ⟨fun p q hpq => Subtype.ext (hS.1 (congrArg Subtype.val hpq)), fun q => ?_⟩
  obtain ⟨p, hp⟩ := hS.2 q.1
  refine ⟨⟨p, RingHom.mem_ker.2 (hP.1 ?_)⟩, Subtype.ext hp⟩
  refine (congrArg (fun g => g.hom p) ((sphereEvaluation n σ).naturality (homOfLE h))).symm.trans ?_
  exact ((congrArg _ hp).trans (RingHom.mem_ker.1 q.2)).trans (map_zero _).symm

/-- The arrow of an invertible face of a simplex is bijective on components and on homotopy
groups. -/
theorem bijective_of_isInvertibleEdge_face {m : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) (θ : m ⟶ op ⦋1⦌) {i j : Fin (m.unop.len + 1)}
    (hi : θ.unop.toOrderHom (0 : Fin 2) = i) (hj : θ.unop.toOrderHom (1 : Fin 2) = j) (h : i ≤ j)
    {x y : (animatedAlgebras k) _⦋0⦌} {e : SSet.Edge x y}
    (he : (animatedAlgebras k).map θ σ = e.edge) (hinv : InfinityCat.IsInvertibleEdge e) :
    Function.Bijective ((piZeroChain σ).map (homOfLE h)).hom.toRingHom ∧
      ∀ n, Function.Bijective (homotopyGroupMap n σ h) := by
  have hP : IsIso ((piZeroChain σ).map (homOfLE h)) :=
    isIso_map_of_isInvertibleEdge_face (piZero k) σ θ hi hj h he hinv
  refine ⟨ConcreteCategory.bijective_of_isIso ((piZeroChain σ).map (homOfLE h)), fun n => ?_⟩
  have : IsIso ((sphereClasses n σ).map (homOfLE h)) :=
    isIso_map_of_isInvertibleEdge_face
      (invariantAlgebra (k := k) (isProductInvariant_homotopyClassesFunctor (sphere.{u} n)))
      σ θ hi hj h he hinv
  exact bijective_homotopyGroupMap_of_isIso σ n h

set_option maxHeartbeats 400000 in
-- the rings of the four vertices are compared by unfolding the chain
/-- Smoothness passes along a chain of four vertices to the first arrow. -/
theorem smooth_of_chain {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    {a b c d : Fin (m.unop.len + 1)} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hs : (((piZeroChain σ).map (homOfLE (hab.trans hbc))).hom.toRingHom.Flat ∧
      ∀ n, (homotopyGroupMap n σ (hab.trans hbc)).IsSemilinearBaseChange) ∧
      ((piZeroChain σ).map (homOfLE (hab.trans hbc))).hom.toRingHom.Smooth)
    (hbd : Function.Bijective ((piZeroChain σ).map (homOfLE (hbc.trans hcd))).hom.toRingHom ∧
      ∀ n, Function.Bijective (homotopyGroupMap n σ (hbc.trans hcd))) :
    (((piZeroChain σ).map (homOfLE hab)).hom.toRingHom.Flat ∧
      ∀ n, (homotopyGroupMap n σ hab).IsSemilinearBaseChange) ∧
      ((piZeroChain σ).map (homOfLE hab)).hom.toRingHom.Smooth := by
  let φ := ((piZeroChain σ).map (homOfLE hab)).hom.toRingHom
  let ψ := ((piZeroChain σ).map (homOfLE (hab.trans hbc))).hom.toRingHom
  let r := ((piZeroChain σ).map (homOfLE hbc)).hom.toRingHom
  let s := ((piZeroChain σ).map (homOfLE hcd)).hom.toRingHom
  have hψ : r.comp φ = ψ :=
    (congrArg (·.hom.toRingHom) ((piZeroChain σ).map_comp (homOfLE hab) (homOfLE hbc))).symm
  have hbd' : ((piZeroChain σ).map (homOfLE (hbc.trans hcd))).hom.toRingHom = s.comp r :=
    congrArg (·.hom.toRingHom) ((piZeroChain σ).map_comp (homOfLE hbc) (homOfLE hcd))
  have hsr : Function.Bijective (s.comp r) := hbd' ▸ hbd.1
  let e := RingEquiv.ofBijective (s.comp r) hsr
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let r' : (piZeroChain σ).obj b →ₐ[(piZeroChain σ).obj a] (piZeroChain σ).obj c :=
    { toRingHom := r, commutes' := fun t => RingHom.congr_fun hψ t }
  let ρ : (piZeroChain σ).obj c →ₐ[(piZeroChain σ).obj a] (piZeroChain σ).obj b :=
    { toRingHom := e.symm.toRingHom.comp s
      commutes' := fun t => e.symm_apply_eq.2 (congrArg s (RingHom.congr_fun hψ t)).symm }
  have hρ : ρ.comp r' = AlgHom.id _ _ := AlgHom.ext fun t => e.symm_apply_apply t
  have hflat : φ.Flat := by
    have : Module.Flat ((piZeroChain σ).obj a) ((piZeroChain σ).obj c) := hs.1.1
    exact Module.Flat.of_retract r'.toLinearMap ρ.toLinearMap
      (congrArg AlgHom.toLinearMap hρ)
  have hsmooth : φ.Smooth := by
    have : Algebra.Smooth ((piZeroChain σ).obj a) ((piZeroChain σ).obj c) := hs.2
    exact Algebra.Smooth.of_retract r' ρ hρ
  refine ⟨⟨hflat, fun n => ?_⟩, hsmooth⟩
  refine (hs.1.2 n).of_retract hψ hsr (homotopyGroupMap n σ hbc) (homotopyGroupMap n σ hcd) ?_
    fun x => homotopyGroupMap_trans σ n hab hbc x
  exact (funext (homotopyGroupMap_trans σ n hbc hcd)) ▸ hbd.2 n

/-- **Smooth maps are closed under retracts under their source.** -/
theorem IsSmooth.of_retract {x y z : (animatedAlgebras k) _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x z} {u : SSet.Edge z y} {v : SSet.Edge y z}
    (hu : homMk (V := (truncation 2).obj (animatedAlgebras k)) e'.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) u.toTruncated =
        homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated)
    (hv : homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) v.toTruncated =
        homMk (V := (truncation 2).obj (animatedAlgebras k)) e'.toTruncated)
    (huv : homMk (V := (truncation 2).obj (animatedAlgebras k)) u.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) v.toTruncated = 𝟙 _)
    (he : IsSmooth e.edge) : IsSmooth e'.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨s₃⟩ := (TwoCells.nonempty_compStruct_iff e' u e).2 hu
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff e v e').2 hv
  obtain ⟨s₀⟩ := (TwoCells.nonempty_compStruct_iff u v (SSet.Edge.id z)).2
    (huv.trans (SSet.Truncated.HomotopyCategory.homMk_id _).symm)
  obtain ⟨T, h₀, h₁, h₃⟩ := SSet.exists_tetrahedron₂ s₀.simplex s₁.simplex s₃.simplex
    (s₁.d₂.trans s₃.d₁.symm) (s₀.d₂.trans s₃.d₀.symm) (s₀.d₀.trans s₁.d₀.symm)
  have f₀₁ : (animatedAlgebras k).map (SimplexCategory.δ 2 ≫ SimplexCategory.δ 3).op T = e'.edge :=
    (Functor.map_comp_apply _ _ _ _).trans ((congrArg _ h₃).trans s₃.d₂)
  have f₀₂ : (animatedAlgebras k).map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 3).op T = e.edge :=
    (Functor.map_comp_apply _ _ _ _).trans ((congrArg _ h₃).trans s₃.d₁)
  have f₁₃ : (animatedAlgebras k).map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 0).op T =
      (SSet.Edge.id z).edge :=
    (Functor.map_comp_apply _ _ _ _).trans ((congrArg _ h₀).trans s₀.d₁)
  have hsm : IsSmooth ((animatedAlgebras k).map
      (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)).op T) := f₀₂.symm ▸ he
  rw [← f₀₁]
  refine (isSmooth_map_iff T _ (i := (0 : Fin 4)) (j := 1) rfl rfl (Fin.zero_le _)).2
    (smooth_of_chain T (a := (0 : Fin 4)) (b := 1) (c := 2) (d := 3) (Fin.zero_le _)
      (show (1 : Fin 4) ≤ 2 by decide) (show (2 : Fin 4) ≤ 3 by decide) ?_ ?_)
  · exact (isSmooth_map_iff T _ (i := (0 : Fin 4)) (j := 2) rfl rfl (Fin.zero_le _)).1 hsm
  · exact bijective_of_isInvertibleEdge_face T _ (i := (1 : Fin 4)) (j := 3) rfl rfl _ f₁₃
      ⟨SSet.Edge.id z, SSet.Edge.id z, ⟨.idComp _⟩, ⟨.idComp _⟩⟩

end DerivedGeometry.animatedAlgebras

end
