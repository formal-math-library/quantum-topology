/-
Tubes exchanged by a map of the cube fill one tangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedPoints
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryWinding

/-!
# Exchanges of tubes

Let tubes in a cube fill a bottom-top tangle and other tubes fill another one. A map of the first
exterior into the second which keeps the boundary and the tubes of the arcs, keeps some of the
circles, and over the remaining circles extends by solid tori that fill the rest of the second
exterior, gives a homeomorphism of the two tangles. This is how an isotopy, a blow down and the
surgery on a clasper with discs act on presentations.

## Main results

* `FiniteTypeFoundations.IsFilledBy.exists_homeomorph_of_exchange`: the exchange.
* `FiniteTypeFoundations.BottomTopTangle.Presents.of_homeomorph`: it keeps what is presented.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f k k' : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- The point of a solid torus from the angles of a point of its boundary. -/
theorem exists_angles {p : Circle × closedBall (0 : ℂ) 1} (hp : ‖(p.2 : ℂ)‖ = 1) :
    ∃ t θ : ℝ, p = (Circle.exp θ,
      ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) := by
  refine ⟨(p.2 : ℂ).arg / (2 * Real.pi), (p.1 : ℂ).arg,
    Prod.ext (Circle.exp_arg p.1).symm (Subtype.ext ?_)⟩
  rw [show 2 * Real.pi * ((p.2 : ℂ).arg / (2 * Real.pi)) = (p.2 : ℂ).arg by field_simp,
    Circle.coe_exp]
  simpa [hp] using (Complex.norm_mul_exp_arg_mul_I (p.2 : ℂ)).symm

variable {K' : ArcIndex g f → ℝ × ℂ → Space}
  {J' : Fin k' → ℝ × ℂ → Space} {B B' : BottomTopTangle g f}

/-- **An exchange of tubes.** The map `Θ` of the exteriors fixes the boundary, carries the tubes
of the arcs and the boundaries of the circles `e i` to those of the second family; on the
boundary of every other circle it agrees with a solid torus `μ j` in the second exterior, and
`Θ` with these tori covers that exterior once. Then the tangles filled by the two families are
homeomorphic by a map keeping the parametrisation of the boundary and the tubes. -/
theorem IsFilledBy.exists_homeomorph_of_exchange (hT : AreTubesOf S K J)
    (hB : IsFilledBy K J B) (hB' : IsFilledBy K' J' B')
    (e : Fin k' ↪ Fin k) (Θ : C(cubeExterior J, cubeExterior J'))
    (μ : Fin k → C(Circle × closedBall (0 : ℂ) 1, cubeExterior J'))
    (hΘ : Function.Injective Θ)
    (hbd : ∀ q : cubeExterior J, (q : Space) ∉ openCube → (Θ q : Space) = q)
    (harc : ∀ (q : cubeExterior J) (a : ArcIndex g f) (p : TubeDomain),
      (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → (Θ q : Space) = K' a ((p.1 : ℝ), (p.2 : ℂ)))
    (hkept : ∀ (q : cubeExterior J) (i : Fin k') (t θ : ℝ),
      (q : Space) = J (e i) (t, Circle.exp θ) → (Θ q : Space) = J' i (t, Circle.exp θ))
    (hlost : ∀ (q : cubeExterior J), ∀ j ∉ range e, ∀ (t θ : ℝ),
      (q : Space) = J j (t, Circle.exp θ) → Θ q = μ j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    (hμ : ∀ j ∉ range e, ∀ j' ∉ range e, ∀ p p', μ j p = μ j' p' → j = j' ∧ p = p')
    (hmeet : ∀ q, ∀ j ∉ range e, ∀ p, Θ q = μ j p → ‖(p.2 : ℂ)‖ = 1)
    (hcover : ∀ x, x ∈ range Θ ∨ ∃ j ∉ range e, x ∈ range (μ j)) :
    ∃ F : B.carrier ≃ₜ B'.carrier, (∀ q, F (B.param q) = B'.param q) ∧
      ∀ a p, F (B.tube a p) = B'.tube a p := by
  classical
  obtain ⟨h, ν, hh, hν, hall, hoff, hpar, htube, htor⟩ := hB
  obtain ⟨h', ν', hh', hν', hall', hoff', hpar', htube', htor'⟩ := hB'
  have : CompactSpace (cubeExterior J) := isCompact_iff_compactSpace.1 hT.isCompact_cubeExterior
  have : T2Space B.carrier := B.isTopologicalManifold.2.1
  have : T2Space B'.carrier := B'.isTopologicalManifold.2.1
  have : CompactSpace B.carrier := B.compactSpace
  let X := cubeExterior J ⊕ Fin k × (Circle × closedBall (0 : ℂ) 1)
  let π : X → B.carrier := Sum.elim h fun x => ν x.1 x.2
  let τ : Fin k → C(Circle × closedBall (0 : ℂ) 1, B'.carrier) := fun j =>
    if hj : j ∈ range e then ν' hj.choose else h'.comp (μ j)
  have hτe : ∀ i, τ (e i) = ν' i := fun i => by
    have hi : e i ∈ range e := mem_range_self i
    simp only [τ, dif_pos hi, e.injective hi.choose_spec]
  have hτo : ∀ j ∉ range e, τ j = h'.comp (μ j) := fun j hj => dif_neg hj
  let G : X → B'.carrier := Sum.elim (h'.comp Θ) fun x => τ x.1 x.2
  have hπc : Continuous π := by
    refine h.continuous.sumElim (continuous_prod_of_discrete_left.2 fun j => (ν j).continuous)
  have hGc : Continuous G :=
    (h'.comp Θ).continuous.sumElim (continuous_prod_of_discrete_left.2 fun j => (τ j).continuous)
  have hπs : Function.Surjective π := fun y => by
    rcases hall.ge (mem_univ y) with ⟨q, rfl⟩ | hy
    · exact ⟨.inl q, rfl⟩
    · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hy
      exact ⟨.inr (j, p), rfl⟩
  -- a point of the boundary of a torus is a point of the exterior
  have hseam : ∀ j p, ‖((p : Circle × closedBall (0 : ℂ) 1).2 : ℂ)‖ = 1 →
      ∃ q, π (.inl q) = π (.inr (j, p)) ∧ G (.inl q) = G (.inr (j, p)) := fun j p hp => by
    obtain ⟨t, θ, rfl⟩ := exists_angles hp
    let q : cubeExterior J :=
      ⟨J j (t, Circle.exp θ), hT.circle_mem_cubeExterior j t (Circle.norm_coe _)⟩
    refine ⟨q, htor q j t θ rfl, ?_⟩
    show h' (Θ q) = τ j _
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      rw [hτe]
      exact htor' _ i t θ (hkept q i t θ rfl)
    · rw [hτo j hj, ContinuousMap.comp_apply, hlost q j hj t θ rfl]
  have hmix : ∀ q j p, π (.inl q) = π (.inr (j, p)) → G (.inl q) = G (.inr (j, p)) :=
    fun q j p hq => by
    obtain ⟨q₀, h₀, h₀'⟩ := hseam j p (hoff q j p hq)
    rwa [hh (hq.trans h₀.symm)]
  have hwell : ∀ x y, π x = π y → G x = G y := by
    rintro (q | ⟨j, p⟩) (q' | ⟨j', p'⟩) hxy
    · rw [hh hxy]
    · exact hmix q j' p' hxy
    · exact (hmix q' j p hxy.symm).symm
    · rw [hν (a₁ := (j, p)) (a₂ := (j', p')) hxy]
  have hGinl : ∀ q q', G (.inl q) = G (.inl q') → q = q' := fun q q' hq => hΘ (hh' hq)
  -- a coincidence after the exchange is one before
  have hmix' : ∀ q j p, G (.inl q) = G (.inr (j, p)) → π (.inl q) = π (.inr (j, p)) :=
    fun q j p hq => by
    have hp : ‖(p.2 : ℂ)‖ = 1 := by
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        exact hoff' (Θ q) i p (hq.trans (congrArg (fun F => F p) (hτe i)))
      · exact hmeet q j hj p (hh' (hq.trans (congrArg (fun F => F p) (hτo j hj))))
    obtain ⟨q₀, h₀, h₀'⟩ := hseam j p hp
    rwa [hGinl q q₀ (hq.trans h₀'.symm)]
  have hinj : ∀ x y, G x = G y → π x = π y := by
    rintro (q | ⟨j, p⟩) (q' | ⟨j', p'⟩) hxy
    · rw [hGinl q q' hxy]
    · exact hmix' q j' p' hxy
    · exact (hmix' q' j p hxy.symm).symm
    by_cases hj : j ∈ range e <;> by_cases hj' : j' ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨i', rfl⟩ := hj'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hν' (a₁ := (i, p)) (a₂ := (i', p'))
        (((congrArg (fun F => F p) (hτe i)).symm.trans hxy).trans
          (congrArg (fun F => F p') (hτe i'))))
      rfl
    · obtain ⟨i, rfl⟩ := hj
      have hx : h' (μ j' p') = ν' i p := ((congrArg (fun F => F p') (hτo j' hj')).symm.trans
        hxy.symm).trans (congrArg (fun F => F p) (hτe i))
      obtain ⟨q, h₀, h₀'⟩ := hseam (e i) p (hoff' _ i p hx)
      exact h₀.symm.trans (hmix' q j' p' (h₀'.trans hxy))
    · obtain ⟨i, rfl⟩ := hj'
      have hx : h' (μ j p) = ν' i p' := ((congrArg (fun F => F p) (hτo j hj)).symm.trans
        hxy).trans (congrArg (fun F => F p') (hτe i))
      obtain ⟨q, h₀, h₀'⟩ := hseam (e i) p' (hoff' _ i p' hx)
      exact (h₀.symm.trans (hmix' q j p (h₀'.trans hxy.symm))).symm
    · obtain ⟨rfl, rfl⟩ := hμ j hj j' hj' p p' (hh'
        (((congrArg (fun F => F p) (hτo j hj)).symm.trans hxy).trans
          (congrArg (fun F => F p') (hτo j' hj'))))
      rfl
  have hsurj : ∀ y, ∃ x, G x = y := fun y => by
    rcases hall'.ge (mem_univ y) with ⟨x, rfl⟩ | hy
    · rcases hcover x with ⟨q, rfl⟩ | ⟨j, hj, p, rfl⟩
      · exact ⟨.inl q, rfl⟩
      · exact ⟨.inr (j, p), congrArg (fun F => F p) (hτo j hj)⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
      exact ⟨.inr (e i, p), congrArg (fun F => F p) (hτe i)⟩
  let F₀ : B.carrier → B'.carrier := G ∘ Function.surjInv hπs
  have hF₀ : ∀ x, F₀ (π x) = G x := fun x => hwell _ _ (Function.surjInv_eq hπs _)
  have hFc : Continuous F₀ := by
    refine ((hπc.isClosedMap.isQuotientMap hπc hπs).continuous_iff).2 ?_
    rwa [show F₀ ∘ π = G from funext hF₀]
  have hFb : Function.Bijective F₀ := ⟨fun y y' hy => by
    rw [← Function.surjInv_eq hπs y, ← Function.surjInv_eq hπs y']
    exact hinj _ _ hy, fun y => by
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨π x, hF₀ x⟩⟩
  refine ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F₀ hFb), fun q' => ?_,
    fun a p => ?_⟩
  · obtain ⟨hcube, hopen⟩ := mem_modelSurface_zero.1 q'.2
    let q : cubeExterior J := ⟨q', hT.boundary_mem_cubeExterior hcube hopen⟩
    show F₀ _ = _
    rw [← hpar q q' rfl, show F₀ (h q) = _ from hF₀ (.inl q)]
    exact hpar' _ q' (hbd q hopen)
  · have hw : ‖(p.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 p.2.2
    let q : cubeExterior J := ⟨K a ((p.1 : ℝ), (p.2 : ℂ)), by
      obtain ⟨h0, h1, h2⟩ := hT.point_mem (p := (Sum.inl a, (p.1 : ℝ), (p.2 : ℂ))) ⟨hw, p.1.2⟩
      refine ⟨h0.le, h1.le, ?_⟩
      rcases h2 with h2 | ⟨b, -, -, h2⟩
      · exact h2.le
      · rw [show K a ((p.1 : ℝ), (p.2 : ℂ)) 2 = _ from h2]
        cases ArcIndex.isTop b <;> simp [faceHeight], fun hm => by
      obtain ⟨j, ⟨t', w'⟩, hw', e'⟩ := mem_iUnion.1 hm
      exact hT.2.2.2.2.2.2.2 a j _ _ t' w' p.1.2 hw
        ((show ‖w'‖ < 1 from hw').le.trans one_le_two) e'.symm⟩
    show F₀ _ = _
    rw [← htube q a p rfl, show F₀ (h q) = _ from hF₀ (.inl q)]
    exact htube' _ a p (harc q a p rfl)

/-- **A homeomorphism which keeps the boundary and the tubes keeps what is presented.** -/
theorem BottomTopTangle.Presents.of_homeomorph {T T' : BottomTopTangle g f} {M : Cobordism g f}
    (h : T.Presents M) (F : T.carrier ≃ₜ T'.carrier) (hF : ∀ q, F (T.param q) = T'.param q)
    (hFt : ∀ a p, F (T.tube a p) = T'.tube a p) : T'.Presents M := by
  obtain ⟨j, hj, hrange, hside, hbot, htube, htop, hloop⟩ := h
  have hext : F '' T.exterior = T'.exterior := by
    simp only [exterior, openTube, image_compl_eq F.bijective, image_iUnion, image_image, hFt]
  have hdug : F '' T.dugFace true = T'.dugFace true := by
    simp only [dugFace, image_union, image_inter F.injective, hext, image_image, image_iUnion,
      hF, hFt]
  have hwithin : ∀ {x : T.carrier} {x' : T'.carrier} {γ δ : I → T.carrier} {γ' δ' : I → T'.carrier},
      HomotopicWithin (T.dugFace true) x γ δ → F x = x' → (∀ s, F (γ s) = γ' s) →
        (∀ s, F (δ s) = δ' s) → HomotopicWithin (T'.dugFace true) x' γ' δ' := by
    rintro x x' γ δ γ' δ' ⟨H, h0, h1, hx, hmem⟩ rfl hγ hδ
    refine ⟨(F : C(T.carrier, T'.carrier)).comp H, fun s => ?_, fun s => ?_,
      fun t => ⟨congrArg F (hx t).1, congrArg F (hx t).2⟩, fun p => ?_⟩
    · show F _ = _
      rw [h0, hγ]
    · show F _ = _
      rw [h1, hδ]
    · rw [← hdug]
      exact mem_image_of_mem _ (hmem p)
  have hpath : ∀ a, (∀ s, F (T.longitude a s) = T'.longitude a s) ∧
      ∀ s, F (T.meridian a s) = T'.meridian a s := fun a => by
    constructor <;> intro s <;>
      simp only [longitude, meridian, Path.trans_apply, Path.symm_apply, Function.comp_apply] <;>
      split_ifs <;> first | exact hF _ | exact hFt _ _
  refine ⟨(F : C(T.carrier, T'.carrier)).comp j, F.isEmbedding.comp hj, ?_, fun p => ?_,
    fun q q' hq => ?_, fun i t θ q hq => ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [ContinuousMap.coe_comp, range_comp, hrange]
    exact hext
  · exact (congrArg F (hside p)).trans (hF _)
  · exact (congrArg F (hbot q q' hq)).trans (hF _)
  · exact (congrArg F (htube i t θ q hq)).trans (hFt _ _)
  · rw [ContinuousMap.comp_assoc, ContinuousMap.coe_comp, range_comp, htop]
    exact hdug
  · exact hwithin (hloop i).1 (hF _) (fun _ => rfl) (hpath _).1
  · exact hwithin (hloop i).2 (hF _) (fun _ => rfl) (hpath _).2

end FiniteTypeFoundations

end
