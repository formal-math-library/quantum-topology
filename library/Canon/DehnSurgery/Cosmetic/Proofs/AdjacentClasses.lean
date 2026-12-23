/-
Adjacent classes of opposite surgeries exclude a homeomorphism.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.MeridianLinking
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Acyclicity.Evaluation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.FieldRootsClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# Adjacent classes of opposite surgeries

Two classes of fields of a surgery are adjacent when, in every frame, the monodromy of the roots
of their difference is one up to sign on the meridian.  If a diffeomorphism carries two adjacent
classes of the surgery `p / q` to two of `-p / q`, the monodromy upstairs is a character of full
order that the diffeomorphism keeps up to sign on the meridians, which the linking form allows
only for `p` dividing two.

## Main results

* `FarFloer.Cosmetic.exists_character_of_primitive`: the character of a primitive.
* `FarFloer.Cosmetic.HasRootMonodromy.of_curveLoopClass_eq`: homologous curves.
* `FarFloer.Cosmetic.dvd_two_of_adjacent_isCarriedBy`: carried adjacent classes.
-/

noncomputable section

open Set Metric CategoryTheory AlgebraicTopology SingularSimplex Canon FloerAnalysis
open scoped Manifold ContDiff
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FarFloer.Cosmetic

namespace FarFloer.Cosmetic

/-- The loop once round a closed curve. -/
abbrev curvePath {X : Type} [TopologicalSpace X] (c : C(Circle, X)) : Path (c 1) (c 1) :=
  circlePath.map c.continuous

/-- **The character of a primitive.**  A one-cochain whose coboundary is a multiple of `p` has,
modulo `p`, on closed curves the values of a character of first homology. -/
theorem exists_character_of_primitive {X : Type} [TopologicalSpace X] {p : ℕ}
    {η : singularCochain X ℤ 1} {α : singularCochain X ℤ 2}
    (hη : singularCoboundary ℤ X ℤ 1 η = (p : ℤ) • α) :
    ∃ φ : AlgebraicTopology.singularHomology ℤ 1 X →+ ZMod p,
      ∀ c : C(Circle, X), φ (curveLoopClass c) = (η (ofPath (curvePath c)) : ZMod p) := by
  let ψ : singularCochain X (ZMod p) 1 := fun σ => (η σ : ZMod p)
  have hψ : singularCoboundary ℤ X (ZMod p) 1 ψ = 0 := funext fun σ => by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (congrFun hη σ)
    simp only [singularCoboundary_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    push_cast at h
    simpa [ψ] using h
  exact ⟨(singularCocycleEval ℤ 1
    (⟨ψ, hψ⟩ : singularCocyclesB ℤ X (ZMod p) 1)).toAddMonoidHom, fun c =>
      Knot.CassonGordon.singularCocycleEval_loopClass _ (curvePath c)⟩

/-- The monodromy along a closed curve depends on the class of the curve in first homology. -/
theorem HasRootMonodromy.of_curveLoopClass_eq {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {e : Fin 3 → (x : X) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {p : ℕ}
    {s t : Manifold.VectorFieldClass (𝓡 3) X} {c m : C(Circle, X)} {k : ZMod p}
    (h : HasRootMonodromy he p s t (curvePath m) k)
    (hcm : curveLoopClass m = curveLoopClass c) : HasRootMonodromy he p s t (curvePath c) k := by
  obtain ⟨u, hu, v, hv, hs, ht, η, hη, hk⟩ := h
  obtain ⟨φ, hφ⟩ := exists_character_of_primitive hη
  exact ⟨u, hu, v, hv, hs, ht, η, hη, by rw [← hφ, ← hcm, hφ, hk]⟩

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- The target of a surgery map of non-zero numerator is a rational homology sphere. -/
theorem isRationalHomologySphere_of_isSurgeryMap (hT : T.IsZeroFramed) {p q : ℤ} (hp : p ≠ 0)
    {N : BordismB.ClosedOrientedManifold 3}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
      N.orientation g) : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨_, hTo, h, a, b, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := id hg
  have hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) N.orientation :=
    ⟨inferInstance, hTo, _, h, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact hs.isRationalHomologySphere hT hp

/-- **Carried adjacent classes.**  If the surgeries `p / q` and `p / -q` have an
orientation-preserving diffeomorphism which carries two classes with monodromy one up to sign on
the meridian to two such classes, then `p` divides two. -/
theorem dvd_two_of_adjacent_isCarriedBy (hT : T.IsZeroFramed) {p q : ℤ} (hp : p ≠ 0)
    {N N' : BordismB.ClosedOrientedManifold 3}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
      N.orientation g)
    {g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N'.carrier}
    (hg' : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => -q)
      N'.orientation g')
    (c : C(Circle, N.carrier)) (hc : ∀ w : Circle, c w = g (T.circleTube 0 (1, (w : ℂ))))
    (c' : C(Circle, N'.carrier)) (hc' : ∀ w : Circle, c' w = g' (T.circleTube 0 (1, (w : ℂ))))
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'.carrier) (hΦ : N.orientation.Preserves N'.orientation Φ)
    {s t : Manifold.VectorFieldClass (𝓡 3) N.carrier}
    {r w : Manifold.VectorFieldClass (𝓡 3) N'.carrier}
    (hs : IsCarriedBy Φ s r) (ht : IsCarriedBy Φ t w)
    (hst : ∀ (e : Fin 3 → (x : N.carrier) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      ∃ k : ZMod p.natAbs, (k = 1 ∨ k = -1) ∧
        HasRootMonodromy he p.natAbs s t (curvePath c) k)
    (hrw : ∀ (e : Fin 3 → (x : N'.carrier) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      ∃ k : ZMod p.natAbs, (k = 1 ∨ k = -1) ∧
        HasRootMonodromy he p.natAbs r w (curvePath c') k) :
    p ∣ 2 := by
  have hN := isRationalHomologySphere_of_isSurgeryMap hT hp hg
  have hN' := isRationalHomologySphere_of_isSurgeryMap hT hp hg'
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  have : ConnectedSpace N'.carrier := hN'.2.2.2.2.1
  obtain ⟨e, he⟩ := FloerAnalysis.SpinClass.exists_isLocalFrameOn N.orientation
  obtain ⟨a, ha, hsk⟩ := hst e he
  obtain ⟨b, hb, u, hu, v, hv, hur, hvw, η, hη, hbη⟩ :=
    hrw _ (Manifold.isLocalFrameOn_pushFrame Φ he)
  obtain ⟨φ, hφ⟩ := exists_character_of_primitive hη
  let f : C(N.carrier, N'.carrier) := ⟨Φ.toHomeomorph, Φ.toHomeomorph.continuous⟩
  have hfc : ofPath ((curvePath c).map Φ.continuous) = ofPath (curvePath (f.comp c)) :=
    ext_toMap fun z => by
      rw [toMap_ofPath, toMap_ofPath]
      rfl
  have hk : HasRootMonodromy he p.natAbs s t (curvePath c) (φ (curveLoopClass (f.comp c))) :=
    HasRootMonodromy.of_isCarriedBy N'.orientation Φ hs ht
      ⟨u, hu, v, hv, hur, hvw, η, hη, by rw [hfc, hφ (f.comp c)]⟩
  have hφc : φ (homologyMap f (curveLoopClass c)) = a := by
    rw [homologyMap_curveLoopClass]
    exact hk.eq hN N.orientation hsk
  have hφc' : φ (curveLoopClass c') = b := (hφ c').trans hbη
  have hb2 : b * b = 1 := by rcases hb with rfl | rfl <;> simp
  have hab : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a = ε • b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [⟨1, Or.inl rfl, by simp⟩, ⟨-1, Or.inr rfl, by simp⟩, ⟨-1, Or.inr rfl, by simp⟩,
      ⟨1, Or.inl rfl, by simp⟩]
  obtain ⟨ε, hε, hab⟩ := hab
  have hord : ∀ n : ℤ, n • φ (curveLoopClass c') = 0 → p ∣ n := fun n hn => by
    have h : (n : ZMod p.natAbs) * b * b = 0 := by
      rw [hφc', zsmul_eq_mul] at hn
      rw [hn, zero_mul]
    rw [mul_assoc, hb2, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact Int.natAbs_dvd.1 h
  have hεφ : φ (homologyMap f (curveLoopClass c)) = ε • φ (curveLoopClass c') := by
    rw [hφc', ← hab]
    exact hφc
  exact dvd_two_of_character_meridian hT hp hg hg' c hc c' hc' Φ hΦ φ hord hε hεφ

end FarFloer.Cosmetic

end
