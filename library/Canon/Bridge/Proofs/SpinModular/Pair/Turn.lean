import Canon.Bridge.Proofs.SpinModular.Pair.Motion
import Canon.Other.Proofs.Lemmas.Knot.Band.Surgery
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BlowUp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId

/-!
# Moved graphs and loops, and the half turn of the cylinder

The end of an ambient isotopy moves a graph with coloured loops without change of the value. The
half turn of space about the first axis turns the horizontal unit circle round and commutes with
the full twists of the cylinder over it, so a circle may be taken to run in either direction.

## Main results

* `Canon.RibbonValue.valueWithLoops_of_motion`
* `Canon.RibbonValue.halfTurn_fullTwist`
* `Canon.RibbonValue.exists_turned_circle`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The differential of the end of an ambient isotopy is injective. -/
lemma injective_mfderiv_end (Φ : AmbientIsotopy) (x : E3) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (Φ.toFun 1) x) := by
  rw [mfderiv_eq_fderiv]
  exact Φ.injective_fderiv_end x

section Moved

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph moved by the end of an ambient isotopy. -/
def moved (G : ClosedGraph C) (Φ : AmbientIsotopy) : ClosedGraph C :=
  ClosedEmbeddedRibbonGraph.map G (Φ.smooth_at 1).contMDiff (Φ.injective_at 1)
    (injective_mfderiv_end Φ)

/-- The moved graph is carried by the end of the isotopy. -/
theorem isCarriedBy_moved (G : ClosedGraph C) (Φ : AmbientIsotopy) :
    EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 (moved G Φ).1 :=
  G.1.isCarriedBy_id.comp_map (Φ.smooth_at 1).contMDiff (Φ.injective_at 1)
    (injective_mfderiv_end Φ) fun _ _ => mdifferentiableAt_id

/-- The moved graph covers the moved points. -/
theorem image_moved (G : ClosedGraph C) (Φ : AmbientIsotopy) :
    (moved G Φ).1.image = Φ.toFun 1 '' G.1.image :=
  G.1.image_map (Φ.smooth_at 1).contMDiff (Φ.injective_at 1) (injective_mfderiv_end Φ)

/-- The moved graph is isotopic to the graph. -/
theorem isIsotopic_moved (G : ClosedGraph C) (Φ : AmbientIsotopy) :
    G.IsIsotopic (moved G Φ) :=
  isIsotopic_of_isCarriedBy_motion Φ (isCarriedBy_moved G Φ)

end Moved

/-- An isotopy that carries coloured loops and a graph keeps the value. -/
theorem valueWithLoops_of_motion {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
    [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)] {ι : Type*} [Fintype ι] {G G' : ClosedGraph C}
    (L L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (Φ : AmbientIsotopy)
    (hL : ∀ i, ∃ h : CircleReparam, (∀ t, Φ.toFun 1 (L.curve i t) = L'.curve (e i) (h.toFun t)) ∧
      AreFramingsHomotopic (fun t => L'.curve (e i) (h.toFun t))
        (fun t => fderiv ℝ (Φ.toFun 1) (L.curve i t) (L.framing i t))
        (fun t => L'.framing (e i) (h.toFun t)))
    (hG : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint L'.toFramedLink.image G'.1.image) (col : ι → C)
    (w : Fin L.numComponents → ι → k) :
    valueWithLoops k G L.toFramedLink col w =
      valueWithLoops k G' L'.toFramedLink col (w ∘ e.symm) := by
  classical
  refine (valueWithLoops_of_disjoint hd col w).trans
    (Eq.trans ?_ (valueWithLoops_of_disjoint hd' col _).symm)
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
  refine congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ fun i => ?_) ?_
  · show w i (f i) = w (e.symm (e i)) (f (e.symm (e i)))
    exact (congrArg (fun j => w j (f j)) (e.symm_apply_apply i)).symm
  · exact value_eq_of_isIsotopic
      (withLoops_isIsotopic_of_motion L L' e Φ hL hG (col ∘ f) hd hd')

/-- The half turn about the first axis. -/
abbrev halfTurn : AmbientIsotopy := CapMoves.rotate π

lemma halfTurn_apply (p : E3) : halfTurn.toFun 1 p = !₂[p 0, -p 1, -p 2] := by
  rw [CapMoves.rotate_apply]
  simp

/-- The smooth step is symmetric about its middle. -/
lemma smoothTransition_one_sub (x : ℝ) :
    smoothTransition (1 - x) = 1 - smoothTransition x := by
  have h := smoothTransition.pos_denom x
  rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq, add_comm
    (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, add_comm (expNegInvGlue (1 - x)),
    div_self h.ne']

/-- The half turn commutes with the full twists. -/
theorem halfTurn_fullTwist (k : ℤ) (p : E3) :
    halfTurn.toFun 1 (fullTwist k p) = fullTwist k (halfTurn.toFun 1 p) := by
  rw [halfTurn_apply p]
  by_cases hp : p 0 ^ 2 + p 1 ^ 2 < 1
  · rw [fullTwist, fullTwist, if_pos hp, if_pos (by simpa using hp), halfTurn_apply]
    have e : 2 * π * k * smoothTransition ((-p 2 + 1) / 2) =
        (k : ℤ) * (2 * π) - 2 * π * k * smoothTransition ((p 2 + 1) / 2) := by
      rw [show (-p 2 + 1) / 2 = 1 - (p 2 + 1) / 2 by ring, smoothTransition_one_sub]
      ring
    ext i
    fin_cases i <;> simp [rotateVertical, e, cos_int_mul_two_pi_sub, sin_int_mul_two_pi_sub] ;
      ring
  · rw [fullTwist, fullTwist, if_neg hp, if_neg (by simpa using hp), halfTurn_apply]

/-- The half turn keeps the wall of the cylinder. -/
lemma halfTurn_mem_twistWall_iff (p : E3) :
    halfTurn.toFun 1 p ∈ twistWall ↔ p ∈ twistWall := by
  simp [halfTurn_apply, twistWall]

/-- The differential of the half turn is itself. -/
lemma fderiv_halfTurn (p v : E3) :
    fderiv ℝ (halfTurn.toFun 1) p v = !₂[v 0, -v 1, -v 2] := by
  let A : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 0, -z 1, -z 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  rw [show halfTurn.toFun 1 = A from funext halfTurn_apply, A.fderiv]
  rfl

open CylinderProfile (point flat)

/-- A framed circle on the horizontal unit circle is carried by the end of an isotopy that
commutes with the full twists and keeps their wall to one that runs anticlockwise. -/
theorem exists_turned_circle (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle) {ε : ℤ}
    (hf : ∀ i, K.framingNumber i = ε) :
    ∃ (Φ : AmbientIsotopy) (K' : SpatialFramedLink) (e : Fin K.numComponents ≃ Fin K'.numComponents)
      (g : CircleReparam),
      (∀ i, Φ.toFun 1 ∘ K.curve i = K'.curve (e i)) ∧
      (∀ i t, K'.framing (e i) t = fderiv ℝ (Φ.toFun 1) (K.curve i t) (K.framing i t)) ∧
      (∀ p, Φ.toFun 1 p ∈ twistWall ↔ p ∈ twistWall) ∧
      (∀ (n : ℤ) p, Φ.toFun 1 (fullTwist n p) = fullTwist n (Φ.toFun 1 p)) ∧
      (∀ i, range (K'.curve i) = horizontalUnitCircle) ∧
      ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
        (hn : ∀ t, θ (t + 1) = θ t + (-ε : ℤ) * (2 * π)) (i : Fin K'.numComponents),
        (∀ t, K'.curve i t = (flat θ _ hθ hn).curve true (g.toFun t)) ∧
          AreFramingsHomotopic (K'.curve i) (K'.framing i)
            (fun t => (flat θ _ hθ hn).field true (g.toFun t)) := by
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  let i₀ : Fin K.numComponents := ⟨0, by omega⟩
  obtain ⟨o, g, hflat⟩ := CylinderProfile.exists_flat_of_range K i₀ (hcirc i₀) (hf i₀)
  cases o
  · let Ψ : AmbientIsotopy := halfTurn
    let K' : SpatialFramedLink :=
      { numComponents := K.numComponents
        curve := fun i t => Ψ.toFun 1 (K.curve i t)
        smooth := fun i => (Ψ.smooth_at 1).comp (K.smooth i)
        periodic := fun i t => congrArg (Ψ.toFun 1) (K.periodic i t)
        deriv_ne_zero := fun i t h => by
          rw [show deriv (fun t => Ψ.toFun 1 (K.curve i t)) t =
            fderiv ℝ (Ψ.toFun 1) (K.curve i t) (deriv (K.curve i) t) from
            ((((Ψ.smooth_at 1).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
              ((K.smooth i).differentiable (by simp) t).hasDerivAt).deriv] at h
          exact K.deriv_ne_zero i t
            (Ψ.injective_fderiv_end _ (h.trans (map_zero _).symm))
        eq_imp := fun i j s t h => K.eq_imp i j s t (Ψ.injective_at 1 h)
        framing := fun i t => fderiv ℝ (Ψ.toFun 1) (K.curve i t) (K.framing i t)
        isFraming := fun i => (K.isFraming i).map (Ψ.smooth_at 1) (Ψ.smooth_inv_at 1)
          (Ψ.left_inv 1) (K.smooth i) (K.periodic i) }
    have hcirc' : ∀ i, range (K'.curve i) = horizontalUnitCircle := fun i => by
      show range (Ψ.toFun 1 ∘ K.curve i) = _
      rw [range_comp, hcirc i]
      have hinv : ∀ x, Ψ.toFun 1 (Ψ.toFun 1 x) = x := fun x => by
        rw [halfTurn_apply, halfTurn_apply]
        ext j; fin_cases j <;> simp
      have hmem : ∀ x ∈ horizontalUnitCircle, Ψ.toFun 1 x ∈ horizontalUnitCircle := fun x hx => by
        rw [halfTurn_apply]
        exact ⟨by simpa using hx.1, by simpa using hx.2⟩
      exact Subset.antisymm (image_subset_iff.2 hmem) fun x hx => ⟨_, hmem x hx, hinv x⟩
    have hf' : K'.framingNumber i₀ = ε :=
      (SpatialFramedLink.framingNumber_eq_of_isotopy (F := K) (G := K') (Equiv.refl _) Ψ
        (fun _ => .id) (fun _ _ => rfl) (fun i => (K'.isFraming i).homotopic_refl) i₀).trans
        (hf i₀)
    obtain ⟨o', g', hflat'⟩ := CylinderProfile.exists_flat_of_range K' i₀ (hcirc' i₀) hf'
    have hdir : ∀ t, K.curve i₀ t = point false (2 * π * g.toFun t) 0 := (hflat
      (fun t => (ε : ℤ) * (2 * π) * t) (by fun_prop) fun t => by
        simp only [Bool.cond_false]; ring).1
    have hdir' : ∀ t, K'.curve i₀ t = point o' (2 * π * g'.toFun t) 0 := (hflat'
      (fun t => (bif o' then -ε else ε : ℤ) * (2 * π) * t) (by fun_prop) fun t => by ring).1
    obtain rfl : o' = true := by
      let g'' : CircleReparam := ⟨fun t => -g.toFun (-t), (g.smooth.comp contDiff_neg).neg,
        fun t => by
          rw [deriv.fun_neg, deriv_comp_neg]
          simpa using g.deriv_pos (-t),
        fun t => by
          have := g.map_add_one (-(t + 1))
          rw [show -(t + 1) + 1 = -t by ring] at this
          linarith⟩
      refine CylinderProfile.eq_not_of_reversed (o := false) (g := g'') (g' := g') fun t => ?_
      rw [← hdir' t]
      show _ = Ψ.toFun 1 (K.curve i₀ t)
      rw [halfTurn_apply, hdir t]
      ext j
      fin_cases j <;> simp [point, g'']
    exact ⟨Ψ, K', Equiv.refl _, g', fun _ => rfl, fun _ _ => rfl, halfTurn_mem_twistWall_iff,
      halfTurn_fullTwist, hcirc', fun θ hθ hn i => Subsingleton.elim (α := Fin K.numComponents)
        i₀ i ▸ hflat' θ hθ hn⟩
  · refine ⟨.refl, K, Equiv.refl _, g, fun _ => rfl, fun i t => ?_, fun _ => Iff.rfl,
      fun _ _ => rfl, hcirc, fun θ hθ hn i => Subsingleton.elim i₀ i ▸ hflat θ hθ hn⟩
    show K.framing i t = fderiv ℝ (fun x : E3 => x) _ _
    simp

end Canon.RibbonValue

end
