import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Bridge.Proofs.SpinModular.Plumbing.TubeMeridian
import Canon.Bridge.Proofs.SpinModular.Plumbing.ZeroFramed
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Reparam
import Canon.Other.Proofs.Lemmas.StateSum.DualLabel

/-!
# A coloured link with a meridian as last component

With framing numbers zero, a last component that is a meridian of a tube round the others
multiplies the value of a coloured link by the value of the Hopf link over the dimension of the
colour of its neighbour, if it is run in the right direction.

## Main results

* `Canon.RibbonValue.exists_zeroFramedValue_mul_qdim`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)] {n : ℕ}

/-- A last component parametrised as the meridian of a tube. -/
private theorem exists_zeroFramedValue_of_eq {K : Knot.Link (𝓡 3) E3 (n + 1)}
    (S : Knot.Tube (K.sublink Fin.castSuccEmb)) (j : Fin n)
    (hK : ∀ t, K (Fin.last n) t = S j (0, Complex.exp (t * Complex.I))) :
    ∃ o : Bool, ∀ (c : Fin (n + 1) → C) [∀ i, HasScalarEnd_o k (c i)],
      zeroFramedValue K k c =
        loopScalar k (c j.castSucc) (bif o then c (Fin.last n) else (c (Fin.last n))ᘁ) *
          zeroFramedValue (K.sublink Fin.castSuccEmb) k fun i => c i.castSucc := by
  have h := S.isOpenTubeFamily_toPeriodOne
  obtain ⟨o, ho⟩ := exists_value_withLoops_meridian h j k C
  refine ⟨o, fun c hs => ?_⟩
  set m := meridian h j
  set F := zeroFramed (K.sublink Fin.castSuccEmb)
  have hm : ∀ i : Fin 1, m.curve i = K.toPeriodOne.curve (Fin.last n) := fun i => funext fun t => by
    rw [Knot.Link.toPeriodOne_curve, hK]
    show S j (2 * π * 0, (unitPoint t : ℂ)) = _
    rw [mul_zero, unitPoint, Circle.coe_exp]
  -- the two links as one
  let e : Fin 1 ⊕ Fin (n + 0) ≃ Fin (n + 1) := (Equiv.sumComm _ _).trans finSumFinEquiv
  let v : Fin (n + 1) → ℝ → E3 := Fin.lastCases (m.framing (0 : Fin 1)) F.framing
  have hvl : v (Fin.last n) = m.framing (0 : Fin 1) := Fin.lastCases_last
  have hvc : ∀ i : Fin n, v i.castSucc = F.framing i := fun i => Fin.lastCases_castSucc i
  have hv : ∀ i, IsFraming (K.toPeriodOne.curve i) (v i) := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [hvl]
      exact hm 0 ▸ m.isFraming (0 : Fin 1)
    · rw [hvc]
      exact F.isFraming i
  set U : SpatialFramedLink := ⟨K.toPeriodOne, v, hv⟩
  have hel : ∀ i : Fin 1, e (.inl i) = Fin.last n := fun i => Fin.ext (by simp [e])
  have her : ∀ i : Fin n, e (.inr i) = i.castSucc := fun i => Fin.ext (by simp [e])
  have hbc : ∀ (i : Fin n) (t : ℝ), U.toFramedLink.band i.castSucc t = F.toFramedLink.band i t :=
    fun i t => Bundle.TotalSpace.ext rfl (heq_of_eq (congrFun (hvc i) t))
  have hbl : ∀ (i : Fin 1) (t : ℝ),
      U.toFramedLink.band (Fin.last n) t = m.toFramedLink.band i t := fun i t => by
    rw [Subsingleton.elim i 0]
    exact Bundle.TotalSpace.ext (congrFun (hm 0) t).symm (heq_of_eq (congrFun hvl t))
  have h0 : ∀ i : Fin (n + 1), U.framingNumber i = 0 := by
    refine Fin.lastCases ?_ fun i => ?_
    · exact (framingNumber_congr (F := U) (G := m) (i := Fin.last n) (j := (0 : Fin 1))
        (hm 0).symm hvl).trans (framingNumber_meridian h j 0)
    · exact (framingNumber_congr (F := U) (G := F) (i := i.castSucc) (j := i) rfl
        (hvc i)).trans (framingNumber_zeroFramed _ i)
  set R := withLoops (emptyGraph C) F.toFramedLink (fun i : Fin n => c i.castSucc)
    (disjoint_emptyGraph _)
  have him : R.1.image = (K.sublink Fin.castSuccEmb).toPeriodOne.image := by
    refine (image_withLoops _ _ _ _).trans ?_
    rw [image_emptyGraph, union_empty]
    exact F.toFramedLink_image_eq
  have hd : Disjoint m.toFramedLink.image R.1.image := by
    rw [him, m.toFramedLink_image_eq]
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i', t', e'⟩ := mem_iUnion.1 hx'
    exact (Fin.castSucc_lt_last i').ne (K.injective (e'.trans (congrFun (hm i) t))).1
  have hcol : ∀ i : Fin n, R.1.loopColour (Fin.castAdd 0 i) = c i.castSucc := fun i =>
    Fin.append_left (fun i : Fin n => c i.castSucc) _ i
  have hloop : ∀ (i : Fin n) t, R.1.loop (Fin.castAdd 0 i) t = F.toFramedLink.band i t :=
    fun i t => congrFun (Fin.append_left F.toFramedLink.band _ i) t
  have h1 := withLoops_isIsotopic_loops R rfl rfl m.toFramedLink U.toFramedLink e
    (fun i => funext fun t => ?_) (fun i => funext fun t => ?_) (fun _ => c (Fin.last n)) hd
  · let a : R.1.Strand := .inl (Fin.castAdd 0 j)
    have ha : R.1.strandColour a = c j.castSucc := hcol j
    have hsa : HasScalarEnd_o k (R.1.strandColour a) := ha ▸ hs j.castSucc
    have h2 := ho R rfl rfl him a (fun _ => mem_univ _)
      (fun t => congrArg Bundle.TotalSpace.proj (hloop j t)) (c (Fin.last n)) hd
    have hc : Sum.elim (fun _ : Fin 1 => c (Fin.last n)) R.1.loopColour ∘ e.symm = c := by
      refine funext fun i => ?_
      obtain ⟨x, rfl⟩ := e.surjective i
      refine (congrArg (Sum.elim (fun _ : Fin 1 => c (Fin.last n)) R.1.loopColour)
        (e.symm_apply_apply x)).trans ?_
      rcases x with x | x
      exacts [(congrArg c (hel x)).symm, (hcol x).trans (congrArg c (her x)).symm]
    refine (colouredValue_eq_zeroFramedValue (K := K) (F := U) (Equiv.refl _) (fun _ _ => rfl) h0 c
      (hs := hs)).symm.trans ((congrArg (colouredValue k U) hc).symm.trans
        ((value_eq_of_isIsotopic h1).symm.trans (h2.trans ?_)))
    have key : ∀ {X Y : C} [HasScalarEnd_o k X] [HasScalarEnd_o k Y] (_ : X = Y) (V : C),
        loopScalar k X V = loopScalar k Y V := by
      rintro X _ _ _ rfl V
      rfl
    exact congrArg (· * _) (key ha _)
  · exact (congrArg (fun x => U.toFramedLink.band x t) (hel i)).trans (hbl i t)
  · exact (congrArg (fun x => U.toFramedLink.band x t) (her i)).trans
      ((hbc i t).trans (hloop i t).symm)

/-- **A last component that is a meridian.** -/
theorem exists_zeroFramedValue_mul_qdim {K : Knot.Link (𝓡 3) E3 (n + 1)}
    (S : Knot.Tube (K.sublink Fin.castSuccEmb)) (j : Fin n)
    (hK : (K.component (Fin.last n)).carrier = (S.meridian j).carrier) :
    ∃ b : Bool, ∀ (c : Fin (n + 1) → C) [∀ i, HasScalarEnd_o k (c i)],
      zeroFramedValue (K.reorient (Fin.lastCases b fun _ => false)) k c * qdim k (c j.castSucc) =
        hopfLinkScalar k (c j.castSucc) (c (Fin.last n)) *
          zeroFramedValue (K.sublink Fin.castSuccEmb) k fun i => c i.castSucc := by
  -- the meridian is the last component up to its parameter and direction
  obtain ⟨b, θ, hθ, hpos, hper, hKS⟩ := FurtherTheory.exists_reparam_of_carrier_eq
    (K := (S.meridian j).toSphere) (K' := (K.component (Fin.last n)).toSphere) (by
      simp only [Knot.Link.toSphere, Knot.Link.carrier_map, hK])
  have hlast : ∀ t, K (Fin.last n) (Knot.Link.flip b (θ t)) =
      S j (0, Complex.exp (t * Complex.I)) :=
    fun t => Knot.stereoInv_injective (hKS t).symm
  let ε : Bool → Fin (n + 1) → Bool := fun b => Fin.lastCases b fun _ => false
  have hεl : ∀ b, ε b (Fin.last n) = b := fun b => Fin.lastCases_last
  have hεc : ∀ b (i : Fin n), ε b i.castSucc = false := fun b i => Fin.lastCases_castSucc i
  let ψ : Fin (n + 1) → ℝ → ℝ := Fin.lastCases θ fun _ => _root_.id
  have hψl : ψ (Fin.last n) = θ := Fin.lastCases_last
  have hψc : ∀ i : Fin n, ψ i.castSucc = _root_.id := fun i => Fin.lastCases_castSucc i
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) ∧ (∀ t, 0 < deriv (ψ i) t) ∧
      ∀ t, ψ i (t + 2 * π) = ψ i t + 2 * π := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [hψl]
      exact ⟨hθ, hpos, hper⟩
    · rw [hψc]
      exact ⟨contDiff_id, fun t => by simp, fun t => rfl⟩
  set M := (K.reorient (ε b)).reparam ψ (fun i => (hψ i).1) (fun i => (hψ i).2.1)
    fun i => (hψ i).2.2
  have hM : ∀ i t, M i t = K i (Knot.Link.flip (ε b i) (ψ i t)) := fun _ _ => rfl
  have hMc : ∀ (i : Fin n) t, M i.castSucc t = K i.castSucc t := fun i t => by
    rw [hM, hεc, hψc]
    rfl
  obtain ⟨o, ho⟩ := exists_zeroFramedValue_of_eq k C (K := M)
    (S.copy (M.sublink Fin.castSuccEmb) hMc) j fun t => by
      rw [hM, hεl, hψl]
      exact hlast t
  have hiso : (K.reorient (ε b)).IsotopicB M := Knot.Link.isotopic_reparam _ _ _ _ _
  have hsub : M.sublink Fin.castSuccEmb = K.sublink Fin.castSuccEmb := Knot.Link.ext hMc
  cases o
  · -- run the other way, in the dual colour
    refine ⟨!b, fun c hs => ?_⟩
    let c₁ : Fin (n + 1) → C := fun i => bif ε true i then (c i)ᘁ else c i
    have hs₁ : ∀ i, HasScalarEnd_o k (c₁ i) := fun i => by
      show HasScalarEnd_o k (bif ε true i then (c i)ᘁ else c i)
      cases ε true i
      exacts [hs i, hasScalarEnd_dual (c i)]
    have hr : K.reorient (ε !b) = (K.reorient (ε b)).reorient (ε true) := by
      rw [Knot.Link.reorient_reorient]
      refine congrArg K.reorient (funext (Fin.lastCases ?_ fun i => ?_))
      · rw [hεl, hεl, hεl, Bool.xor_true]
      · rw [hεc, hεc, hεc, Bool.xor_false]
    have hc : (fun i : Fin n => c₁ i.castSucc) = fun i => c i.castSucc := funext fun i => by
      simp only [c₁, hεc, cond_false]
    have hl : c₁ (Fin.last n) = (c (Fin.last n))ᘁ := by simp only [c₁, hεl, cond_true]
    have h1 := ho c₁
    rw [hsub, hc] at h1
    refine (congrArg (fun L => zeroFramedValue L k c * _) hr).trans ?_
    rw [zeroFramedValue_reorient (ε true) c₁ c fun i => ⟨Iso.refl _⟩,
      zeroFramedValue_eq_of_isotopicB hiso, h1, mul_right_comm]
    have hj : c₁ j.castSucc = c j.castSucc := congrFun hc j
    have e : (c₁ (Fin.last n))ᘁ ≅ c (Fin.last n) :=
      eqToIso (by rw [hl]) ≪≫ (PivotalCategory.pivotalIso (c (Fin.last n))).symm
    refine congrArg (· * _) (Eq.trans ?_ (hopfLinkScalar_congr (eqToIso hj) e))
    rw [hopfLinkScalar_eq_loopScalar_mul, ← hj]
    rfl
  · refine ⟨b, fun c hs => ?_⟩
    refine (congrArg (· * _) (zeroFramedValue_eq_of_isotopicB hiso c)).trans ?_
    rw [ho c, hsub, hopfLinkScalar_eq_loopScalar_mul, mul_right_comm]
    rfl

end Canon.RibbonValue

end
