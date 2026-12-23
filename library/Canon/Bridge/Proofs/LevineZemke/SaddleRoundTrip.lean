/-
A saddle and back, through relabellings.
-/
import Canon.Bridge.Proofs.BarNatan.BandReading
import Canon.Bridge.Proofs.BarNatan.BirthStep
import Canon.Bridge.Proofs.BarNatan.SaddlePieces
import Canon.Bridge.Proofs.LevineZemke.MorseDots
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition

/-!
# A saddle and back, through relabellings

Two readings, one of a saddle step and one of the same step backwards, have bands of which each
undoes the other.  A saddle followed by such a band, with the relabellings between them, is the sum
of the dots at the ends of the first band, with sign `+`.

## Main definitions

* `Canon.LinkHomology.IsReversedBand`: a band that undoes another through relabellings.

## Main results

* `Canon.LinkHomology.relabelChains_comp_of_isPlanar`: relabellings compose on chains;
* `Canon.LinkHomology.saddleChains_comp_pointDot_of_isEndPlace`: a dot at an end slides to either
  side;
* `Canon.LinkHomology.IsReversedBand.comp_saddleChains`: a saddle and back;
* `Canon.LinkHomology.DressedStep.isReversedBand`: the bands of a step and of its reverse.
-/

noncomputable section

open Sum Function

namespace Canon.LinkHomology

open UnorientedVirtualTangleDiagram KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' D'' : LinkDiagram}

/-- Two names of one place are on one circle in every state. -/
theorem markedCircle_eq_of_samePlace {p q : MarkedPoint D.toUnorientedDiagram}
    (h : D.SamePlace p q) (B : Finset (Fin D.numCrossings)) :
    markedCircle p B = markedCircle q B := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · rfl
  · exact D.toUnorientedDiagram.circleThrough_edge B z

/-- Points on one circle in every state have one dot. -/
theorem pointDot_congr {p q : MarkedPoint D.toUnorientedDiagram}
    (h : ∀ B, markedCircle p B = markedCircle q B) : pointDot R D p = pointDot R D q :=
  LinearMap.ext fun v => funext fun ⟨B, y⟩ => by rw [pointDot_apply, pointDot_apply, h B]

/-- Two names of one place have one dot. -/
theorem pointDot_eq_of_samePlace {p q : MarkedPoint D.toUnorientedDiagram}
    (h : D.SamePlace p q) : pointDot R D p = pointDot R D q :=
  pointDot_congr (markedCircle_eq_of_samePlace h)

/-- Points on one circle of a state have one dot on the generators there. -/
theorem pointDot_single_congr {p q : MarkedPoint D.toUnorientedDiagram}
    {B : Finset (Fin D.numCrossings)} (h : markedCircle p B = markedCircle q B)
    (x : D.Circle B → KhovanovLabel) :
    pointDot R D p (Pi.single ⟨B, x⟩ 1) = pointDot R D q (Pi.single ⟨B, x⟩ 1) := by
  rw [pointDot_single, pointDot_single]
  exact h ▸ rfl

/-- Points on one circle of a state have one coordinate of their dots there. -/
theorem pointDot_apply_congr {p q : MarkedPoint D.toUnorientedDiagram}
    {B : Finset (Fin D.numCrossings)} (h : markedCircle p B = markedCircle q B) (v : Chains R D)
    (y : D.Circle B → KhovanovLabel) : pointDot R D p v ⟨B, y⟩ = pointDot R D q v ⟨B, y⟩ := by
  rw [pointDot_apply, pointDot_apply, h]

/-- **Relabellings compose on chains.** -/
theorem relabelChains_comp_of_isPlanar {M : D.Relabelling D'} {N : D'.Relabelling D''}
    {P : D.Relabelling D''} (hc : ∀ c, P.crossing c = N.crossing (M.crossing c))
    (hk : ∀ i, P.circle i = N.circle (M.circle i))
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar) :
    relabelChains R N ∘ₗ relabelChains R M = relabelChains R P := by
  refine linearMap_ext_pointDot (fun p => pointDot R D'' (P.point p)) (fun p => ?_)
    (fun p => relabelChains_comp_pointDot P hD hD'' p) fun B => ?_
  · rw [LinearMap.comp_assoc, relabelChains_comp_pointDot M hD hD', ← LinearMap.comp_assoc,
      relabelChains_comp_pointDot N hD' hD'', point_of_comp hc hk p, LinearMap.comp_assoc]
  · rw [LinearMap.comp_apply, relabelChains_onesChain, map_smul, relabelChains_onesChain,
      relabelChains_onesChain, smul_smul, image_crossing_of_comp hc B, ← pow_add]
    congr 1
    refine neg_one_pow_congr ?_
    have h := even_inversionsOn_comp M.crossing.injective N.crossing.injective B
    rw [show (N.crossing ∘ M.crossing : Fin D.numCrossings → Fin D''.numCrossings) = P.crossing
      from funext fun c => (hc c).symm] at h
    rw [Nat.even_add, Nat.even_add] at h
    rw [Nat.even_add]
    tauto

/-- The identities act as the identity. -/
theorem relabelChains_identityRelabelling (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) :
    relabelChains R (identityRelabelling D) = LinearMap.id := by
  refine linearMap_ext_pointDot (fun p => pointDot R D p) (fun p => ?_) (fun p => by simp)
    fun B => ?_
  · rw [relabelChains_comp_pointDot _ hD hD]
    congr 2
    rcases p with x | k <;> rfl
  · rw [relabelChains_onesChain, LinearMap.id_apply,
      show ⇑(identityRelabelling D).crossing = id from rfl,
      inversionsOn_of_strictMono strictMono_id, pow_zero, one_smul, Finset.image_id]

/-- A relabelling has a left inverse on chains. -/
theorem relabelChains_inverse_comp (M : D.Relabelling D')
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) :
    relabelChains R M.inverse ∘ₗ relabelChains R M = LinearMap.id := by
  rw [relabelChains_comp_of_isPlanar (M := M) (N := M.inverse) (P := identityRelabelling D)
    (fun c => (M.crossing.symm_apply_apply c).symm) (fun c => (M.circle.symm_apply_apply c).symm)
    hD hD' hD, relabelChains_identityRelabelling hD]

/-- Points correspond to circles as they do after a relabelling. -/
theorem markedCircle_relabelling_eq_iff (M : D.Relabelling D')
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (B : Finset (Fin D.numCrossings)) (p q : MarkedPoint D.toUnorientedDiagram) :
    markedCircle (M.point p) (B.image M.crossing) = markedCircle (M.point q) (B.image M.crossing) ↔
      markedCircle p B = markedCircle q B := by
  have h₁ := relabelCircle_closedCircleOf hD hD' M B p
  have h₂ := relabelCircle_closedCircleOf hD hD' M B q
  refine (closedCircleOf_eq_iff_markedCircle hD' _ _).symm.trans
    (Iff.trans ?_ (closedCircleOf_eq_iff_markedCircle hD _ _))
  exact ⟨fun e => (relabelCircle hD hD' M B).injective (h₁.trans (e.trans h₂.symm)),
    fun e => h₁.symm.trans ((congrArg _ e).trans h₂)⟩

section Saddle

variable (b : D.SaddleBand)

/-- **A saddle carries the dot at an end of its band to the dot at either side.** -/
theorem saddleChains_comp_pointDot_of_isEndPlace (hD : D.IsPlanar)
    (hD' : (D.saddle b).IsPlanar) {p : MarkedPoint D.toUnorientedDiagram}
    {q : MarkedPoint (D.saddle b).toUnorientedDiagram} (hp : b.IsEndPlace p)
    (hq : b.IsSidePlace q) :
    saddleChains R 0 0 b ∘ₗ pointDot R D p =
      pointDot R (D.saddle b) q ∘ₗ saddleChains R 0 0 b := by
  classical
  have h : ∀ i : Bool, saddleChains R 0 0 b ∘ₗ pointDot R D (pointBefore b (.inr i)) =
      pointDot R (D.saddle b) (pointAfter b (.inr i)) ∘ₗ saddleChains R 0 0 b := fun i =>
    saddleChains_comp_pointDot b hD hD' _
  -- in each state one of the pairs is on one circle
  have cross : saddleChains R 0 0 b ∘ₗ pointDot R D b.ends.1 =
      pointDot R (D.saddle b) b.newEnds.2 ∘ₗ saddleChains R 0 0 b := by
    refine (Pi.basisFun R _).ext fun g => funext fun g' => ?_
    obtain ⟨B, x⟩ := g
    obtain ⟨B', y⟩ := g'
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
    swap
    · refine Eq.trans ?_ (pointDot_apply R (D.saddle b) _ _ _ _).symm
      rw [pointDot_single,
        saddleChains_single_of_state_ne (g := ⟨B, x⟩) b 0 0
          (g' := ⟨B', update y (markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.2 B')
            .one⟩) hB, ite_self]
      split_ifs
      · exact saddleChains_single_of_state_ne (g' := ⟨B', y⟩) b 0 0 hB
      · rw [map_zero]; rfl
    subst B'
    rcases isSaddle_band b hD hD' B with hm | hm
    · have e : markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.1 B =
          markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.2 B :=
        (circlesAfter_iff b (.inr false) (.inr true)).1 hm.rel
      exact (congrFun (LinearMap.congr_fun (h false) _) _).trans (pointDot_apply_congr e _ _)
    · have e : markedCircle b.ends.1 B = markedCircle b.ends.2 B :=
        (circlesBefore_iff b (.inr false) (.inr true)).1 hm.rel
      rw [pointDot_single_congr e x]
      exact congrFun (LinearMap.congr_fun (h true) _) _
  have h₁ : saddleChains R 0 0 b ∘ₗ pointDot R D b.ends.1 =
      pointDot R (D.saddle b) b.newEnds.1 ∘ₗ saddleChains R 0 0 b := h false
  have h₂ : saddleChains R 0 0 b ∘ₗ pointDot R D b.ends.2 =
      pointDot R (D.saddle b) b.newEnds.2 ∘ₗ saddleChains R 0 0 b := h true
  rcases (b.isEndPlace_iff p).1 hp with hp | hp <;>
    rcases (b.isSidePlace_iff q).1 hq with hq | hq <;>
    rw [← pointDot_eq_of_samePlace hp, ← pointDot_eq_of_samePlace hq]
  exacts [h₁, cross, h₂.trans (cross.symm.trans h₁), h₂]

variable {b}

/-- A band `b'` of a relabelled copy of the code after a saddle along `b` that undoes it: through
the relabellings the crossings keep their names, the ends of each band are the sides of the other
and the free circles off the bands come back. -/
structure IsReversedBand {E : LinkDiagram} (b : D.SaddleBand) (b' : E.SaddleBand)
    (M : (D.saddle b).Relabelling E) (N : (E.saddle b').Relabelling D) : Prop where
  /-- The crossings keep their names. -/
  crossing_eq : ∀ c : Fin D.numCrossings, N.crossing (M.crossing c) = c
  /-- The ends of the band are the sides of the first. -/
  isEndPlace_iff : ∀ q, b'.IsEndPlace (M.point q) ↔ b.IsSidePlace q
  /-- Its sides are the ends of the first. -/
  isSidePlace_iff : ∀ q, b'.IsSidePlace q ↔ b.IsEndPlace (N.point q)
  /-- The circles off the band come back. -/
  point_eq : ∀ k, ¬ b.IsEndPlace (.inr k) →
    N.point (b'.point (M.point (b.point (.inr k)))) = .inr k

variable {E : LinkDiagram} {b' : E.SaddleBand} {M : (D.saddle b).Relabelling E}
  {N : (E.saddle b').Relabelling D}

/-- The sum of the dots at two pairs of names of the same two places is one. -/
theorem pointDot_add_eq {p₁ p₂ q₁ q₂ : MarkedPoint D.toUnorientedDiagram}
    (h : D.SamePlace p₁ q₁ ∧ D.SamePlace p₂ q₂ ∨ D.SamePlace p₁ q₂ ∧ D.SamePlace p₂ q₁) :
    pointDot R D p₁ + pointDot R D p₂ = pointDot R D q₁ + pointDot R D q₂ := by
  rcases h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    rw [pointDot_eq_of_samePlace e₁, pointDot_eq_of_samePlace e₂]
  exact add_comm _ _

/-- Two points are on one circle when two other names of their places are. -/
theorem markedCircle_eq_iff_of_samePlace {p₁ p₂ q₁ q₂ : MarkedPoint D.toUnorientedDiagram}
    (h : D.SamePlace p₁ q₁ ∧ D.SamePlace p₂ q₂ ∨ D.SamePlace p₁ q₂ ∧ D.SamePlace p₂ q₁)
    (B : Finset (Fin D.numCrossings)) :
    markedCircle p₁ B = markedCircle p₂ B ↔ markedCircle q₁ B = markedCircle q₂ B := by
  rcases h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    rw [markedCircle_eq_of_samePlace e₁ B, markedCircle_eq_of_samePlace e₂ B]
  exact eq_comm

/-- **A saddle and back through relabellings is the sum of the dots at the ends of its band.** -/
theorem IsReversedBand.comp_saddleChains (h : IsReversedBand b b' M N)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hS : (VirtualTangleDiagram.ofLinkDiagram (D.saddle b)).IsPlanar)
    (hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar)
    (hS' : (VirtualTangleDiagram.ofLinkDiagram (E.saddle b')).IsPlanar) :
    relabelChains R N ∘ₗ saddleChains R 0 0 b' ∘ₗ relabelChains R M ∘ₗ saddleChains R 0 0 b =
      pointDot R D b.ends.1 + pointDot R D b.ends.2 := by
  classical
  have hS₀ := isPlanar_of_ofLinkDiagram hS
  have hE₀ := isPlanar_of_ofLinkDiagram hE
  have hS'₀ := isPlanar_of_ofLinkDiagram hS'
  set G := relabelChains R N ∘ₗ saddleChains R 0 0 b' ∘ₗ relabelChains R M with hG
  have hpush : ∀ q r, saddleChains R 0 0 b' ∘ₗ pointDot R E (M.point q) =
      pointDot R (E.saddle b') r ∘ₗ saddleChains R 0 0 b' →
      G ∘ₗ pointDot R (D.saddle b) q = pointDot R D (N.point r) ∘ₗ G := fun q r e => by
    refine LinearMap.ext fun v => ?_
    have e₁ := LinearMap.congr_fun (relabelChains_comp_pointDot (R := R) M hS hE q) v
    have e₂ := LinearMap.congr_fun e (relabelChains R M v)
    have e₃ := LinearMap.congr_fun (relabelChains_comp_pointDot (R := R) N hS' hD r)
      (saddleChains R 0 0 b' (relabelChains R M v))
    simp only [hG, LinearMap.comp_apply] at e₁ e₂ e₃ ⊢
    exact (congrArg _ (congrArg _ e₁)).trans ((congrArg _ e₂).trans e₃)
  have hNsurj : ∀ p, ∃ r, N.point r = p := fun p => ⟨N.inverse.point p, N.point_point_inverse p⟩
  have hdots : ∀ e, G ∘ₗ pointDot R (D.saddle b) (pointAfter b e) =
      pointDot R D (pointBefore b e) ∘ₗ G := by
    have hend : ∀ p q, b.IsEndPlace p → b.IsSidePlace q →
        G ∘ₗ pointDot R (D.saddle b) q = pointDot R D p ∘ₗ G := fun p q hp hq => by
      obtain ⟨r, rfl⟩ := hNsurj p
      exact hpush q r (saddleChains_comp_pointDot_of_isEndPlace b' hE₀ hS'₀
        ((h.isEndPlace_iff q).2 hq) ((h.isSidePlace_iff r).2 hp))
    rintro ((y | k) | (_ | _))
    · have e := hpush (b.point (.inl y)) (b'.point (M.point (b.point (.inl y))))
        (saddleChains_comp_pointDot b' hE₀ hS'₀ (.inl (M.point (b.point (.inl y)))))
      have e' : N.point (b'.point (M.point (b.point (.inl y)))) = .inl y := by
        rw [point_inl b y]
        show N.point (b'.point (.inl (M.crossing y.1, y.2))) = _
        rw [point_inl b']
        exact congrArg Sum.inl (Prod.ext (h.crossing_eq y.1) rfl)
      rw [e'] at e
      exact e
    · by_cases hk : b.IsEndPlace (.inr k)
      · exact hend _ _ hk (b.isSidePlace_point hk)
      · have e := hpush (b.point (.inr k)) (b'.point (M.point (b.point (.inr k))))
          (saddleChains_comp_pointDot b' hE₀ hS'₀ (.inl (M.point (b.point (.inr k)))))
        rw [h.point_eq k hk] at e
        exact e
    · exact hend _ _ ((b.isEndPlace_iff _).2 (.inl (.inl rfl)))
        ((b.isSidePlace_iff _).2 (.inl (.inl rfl)))
    · exact hend _ _ ((b.isEndPlace_iff _).2 (.inr (.inl rfl)))
        ((b.isSidePlace_iff _).2 (.inr (.inl rfl)))
  have hsides : E.SamePlace b'.ends.1 (M.point b.newEnds.1) ∧
      E.SamePlace b'.ends.2 (M.point b.newEnds.2) ∨
      E.SamePlace b'.ends.1 (M.point b.newEnds.2) ∧
      E.SamePlace b'.ends.2 (M.point b.newEnds.1) := by
    have hMsurj : ∀ p, ∃ q, M.point q = p := fun p =>
      ⟨M.inverse.point p, M.point_point_inverse p⟩
    have key : ∀ p, b'.IsEndPlace p →
        E.SamePlace (M.point b.newEnds.1) p ∨ E.SamePlace (M.point b.newEnds.2) p := fun p hp => by
      obtain ⟨q, rfl⟩ := hMsurj p
      exact ((b.isSidePlace_iff q).1 ((h.isEndPlace_iff q).1 hp)).imp (·.map M) (·.map M)
    exact LinkDiagram.samePlace_pair
      ((b'.isEndPlace_iff _).1 ((h.isEndPlace_iff _).2 ((b.isSidePlace_iff _).2 (.inl (.inl rfl)))))
      ((b'.isEndPlace_iff _).1 ((h.isEndPlace_iff _).2 ((b.isSidePlace_iff _).2 (.inr (.inl rfl)))))
      (key _ ((b'.isEndPlace_iff _).2 (.inl (.inl rfl))))
      (key _ ((b'.isEndPlace_iff _).2 (.inr (.inl rfl))))
  have hends : D.SamePlace (N.point b'.newEnds.1) b.ends.1 ∧
      D.SamePlace (N.point b'.newEnds.2) b.ends.2 ∨
      D.SamePlace (N.point b'.newEnds.1) b.ends.2 ∧
      D.SamePlace (N.point b'.newEnds.2) b.ends.1 := by
    have key : ∀ p, b.IsEndPlace p → D.SamePlace (N.point b'.newEnds.1) p ∨
        D.SamePlace (N.point b'.newEnds.2) p := fun p hp => by
      obtain ⟨r, rfl⟩ := hNsurj p
      exact ((b'.isSidePlace_iff r).1 ((h.isSidePlace_iff r).2 hp)).imp (·.map N) (·.map N)
    exact LinkDiagram.samePlace_pair (key _ ((b.isEndPlace_iff _).2 (.inl (.inl rfl))))
      (key _ ((b.isEndPlace_iff _).2 (.inr (.inl rfl))))
      ((b.isEndPlace_iff _).1
        ((h.isSidePlace_iff _).1 ((b'.isSidePlace_iff _).2 (.inl (.inl rfl)))))
      ((b.isEndPlace_iff _).1
        ((h.isSidePlace_iff _).1 ((b'.isSidePlace_iff _).2 (.inr (.inl rfl)))))
  have hB : ∀ B : Finset (Fin D.numCrossings),
      ((B.image M.crossing : Finset (Fin E.numCrossings))).image N.crossing = B := fun B => by
    exact Finset.image_image.trans
      ((Finset.image_congr fun c _ => h.crossing_eq c).trans Finset.image_id')
  have hones : ∀ B : Finset (Fin D.numCrossings), G (onesChain R (D.saddle b) B) =
      (1 : R) • if markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.1 B =
          markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.2 B then
        pointDot R D b.ends.1 (onesChain R D B) + pointDot R D b.ends.2 (onesChain R D B)
      else onesChain R D B := fun B => by
    set B' : Finset (Fin E.numCrossings) := B.image M.crossing
    have hsign : (-1 : R) ^ inversionsOn M.crossing B *
        (-1 : R) ^ inversionsOn N.crossing (B' : Finset (Fin (E.saddle b').numCrossings)) = 1 := by
      have he := even_inversionsOn_comp M.crossing.injective
        (g := fun c : Fin E.numCrossings => (N.crossing c : Fin D.numCrossings))
        N.crossing.injective B
      have hcomp : inversionsOn ((fun c : Fin E.numCrossings => (N.crossing c : Fin D.numCrossings))
          ∘ M.crossing) B = 0 :=
        (congrArg (fun f : Fin D.numCrossings → Fin D.numCrossings => inversionsOn f B)
          (funext h.crossing_eq)).trans (inversionsOn_of_strictMono strictMono_id B)
      rw [← pow_add]
      exact (((congrArg (_ + _ + ·) hcomp).trans (Nat.add_zero _)) ▸ he :).neg_one_pow
    have hcond : markedCircle b'.ends.1 B' = markedCircle b'.ends.2 B' ↔
        markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.1 B =
          markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.2 B :=
      (markedCircle_eq_iff_of_samePlace hsides B').trans
        (markedCircle_relabelling_eq_iff M hS hE B _ _)
    have hN : relabelChains R N (onesChain R (E.saddle b') B') =
        (-1 : R) ^ inversionsOn N.crossing (B' : Finset (Fin (E.saddle b').numCrossings)) •
          onesChain R D B := (relabelChains_onesChain N B').trans (by erw [hB B])
    have hNdot : ∀ r,
        relabelChains R N (pointDot R (E.saddle b') r (onesChain R (E.saddle b') B')) =
        (-1 : R) ^ inversionsOn N.crossing (B' : Finset (Fin (E.saddle b').numCrossings)) •
          pointDot R D (N.point r) (onesChain R D B) := fun r =>
      (LinearMap.congr_fun (relabelChains_comp_pointDot N hS' hD r) _).trans
        (by rw [LinearMap.comp_apply, hN, map_smul])
    have hM : relabelChains R M (onesChain R (D.saddle b) B) =
        (-1 : R) ^ inversionsOn M.crossing B • onesChain R E B' := relabelChains_onesChain M B
    rw [one_smul, hG, LinearMap.comp_apply, LinearMap.comp_apply, hM, map_smul,
      saddleChains_onesChain b' hE₀ hS'₀, map_smul]
    by_cases hc : markedCircle b'.ends.1 B' = markedCircle b'.ends.2 B'
    · rw [if_pos hc, if_pos (hcond.1 hc), map_add]
      erw [hNdot, hNdot]
      rw [← smul_add, smul_smul, hsign, one_smul, ← LinearMap.add_apply, ← LinearMap.add_apply,
        pointDot_add_eq hends]
    · rw [if_neg hc, if_neg (mt hcond.2 hc)]
      erw [hN]
      rw [smul_smul, hsign, one_smul]
  have hrt := saddleChains_roundTrip b (isPlanar_of_ofLinkDiagram hD) hS₀ 1 G hdots hones
  rw [one_smul, hG, LinearMap.comp_assoc, LinearMap.comp_assoc] at hrt
  exact hrt

end Saddle

namespace DressedStep

variable {P Q : Σ P : Diagram.PD, P.Orientation} {D E : LinkDiagram} {b : D.SaddleBand}
  {b' : E.SaddleBand} {pre : (P.1.toLinkDiagram P.2).Relabelling D}
  {post : (D.saddle b).Relabelling (Q.1.toLinkDiagram Q.2)}
  {pre' : (Q.1.toLinkDiagram Q.2).Relabelling E}
  {post' : (E.saddle b').Relabelling (P.1.toLinkDiagram P.2)} {s : Knot.MovieStep P Q}
  {s' : Knot.MovieStep Q P}

/-- **The band of a step and that of the step backwards undo each other.** -/
theorem isReversedBand (hμ : Underlies ⟨D, D.saddle b, pre, .saddle D b, post⟩ s)
    (hν : Underlies ⟨E, E.saddle b', pre', .saddle E b', post'⟩ s')
    (hd : ∀ x y, s'.dart y x ↔ s.dart x y) (hl : ∀ k l, s'.loop l k ↔ s.loop k l)
    (hld : ∀ l x, s'.loopDart l x ↔ s.dartLoop x l)
    (hdl : ∀ y k, s'.dartLoop y k ↔ s.loopDart k y) :
    IsReversedBand b b' (LinkDiagram.Relabelling.between pre' post.inverse)
      (LinkDiagram.Relabelling.between pre post'.inverse) := by
  classical
  obtain ⟨-, hd₁, hl₁, hld₁, hdl₁⟩ := hμ
  obtain ⟨-, hd₂, hl₂, hld₂, hdl₂⟩ := hν
  set μ : DressedStep (P.1.toLinkDiagram P.2) (Q.1.toLinkDiagram Q.2) :=
    ⟨D, D.saddle b, pre, .saddle D b, post⟩
  set ν : DressedStep (Q.1.toLinkDiagram Q.2) (P.1.toLinkDiagram P.2) :=
    ⟨E, E.saddle b', pre', .saddle E b', post'⟩
  set M := LinkDiagram.Relabelling.between pre' post.inverse
  set N := LinkDiagram.Relabelling.between pre post'.inverse
  have hMc : ∀ c, M.crossing c = pre'.crossing (post.crossing c) := fun _ => rfl
  have hNc : ∀ c, N.crossing c = pre.crossing (post'.crossing c) := fun _ => rfl
  have hMk : ∀ k, M.circle k = pre'.circle (post.circle k) := fun _ => rfl
  have hNk : ∀ k, N.circle k = pre.circle (post'.circle k) := fun _ => rfl
  have hcr : ∀ c e, μ.stepRel.crossing c e ↔ ν.stepRel.crossing e c := fun c e => by
    simpa using (hd₁ (c, 0) (e, 0)).symm.trans ((hd _ _).symm.trans (hd₂ (e, 0) (c, 0)))
  have hci : ∀ k l, μ.stepRel.circle k l ↔ ν.stepRel.circle l k := fun k l =>
    (hl₁ k l).symm.trans ((hl k l).symm.trans (hl₂ l k))
  have hks : ∀ l x, ν.stepRel.circleSlot l x ↔ μ.stepRel.slotCircle x l := fun l x =>
    (hld₂ l x).symm.trans ((hld l _).trans (hdl₁ x l))
  have hsk : ∀ y k, ν.stepRel.slotCircle y k ↔ μ.stepRel.circleSlot k y := fun y k =>
    (hdl₂ y k).symm.trans ((hdl _ k).trans (hld₁ k y))
  have hc : ∀ c : Fin D.numCrossings, N.crossing (M.crossing c) = c := fun c => by
    have h := (hcr (pre.crossing.symm c) (post.crossing c)).1 ((stepRel_crossing_iff μ _ _).2
      ⟨c, (pre.crossing.apply_symm_apply c).symm, rfl⟩)
    obtain ⟨d, hd', he⟩ := (stepRel_crossing_iff ν _ _).1 h
    obtain rfl : d = pre'.crossing (post.crossing c) := hd'
    exact (congrArg pre.crossing he).trans (pre.crossing.apply_symm_apply c)
  have hcircle : ∀ l l', (MovieStep.saddle E b').stepRel.circle (M.circle l) l' ↔
      (MovieStep.saddle D b).stepRel.circle (N.circle l') l := fun l l' => by
    have h := hci (post'.circle l') (post.circle l)
    rw [stepRel_circle_iff, stepRel_circle_iff] at h
    rw [hMk, hNk]
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨j, hj, he⟩ := h.2 ⟨l', hr, rfl⟩
      exact post.circle.injective he ▸ hj
    · obtain ⟨j, hj, he⟩ := h.1 ⟨l, hr, rfl⟩
      exact post'.circle.injective he ▸ hj
  have hsk' : ∀ (y : Fin D.numCrossings × Fin 4) k,
      (MovieStep.saddle E b').stepRel.slotCircle (Prod.map M.crossing id y) k ↔
      (MovieStep.saddle D b).stepRel.circleSlot (N.circle k) y := fun y k => by
    have h := hsk (Prod.map post.crossing id y) (post'.circle k)
    constructor
    · intro hr
      obtain ⟨d, hd', he⟩ := (stepRel_circleSlot_iff μ _ _).1 (h.1 (.inl ⟨k, .inr
        ⟨(M.crossing y.1 : Fin E.numCrossings), rfl, hr⟩, rfl⟩))
      obtain rfl : d = y.1 := post.crossing.injective he
      exact hd'
    · intro hr
      obtain ⟨j, hj, he⟩ | ⟨d, -, hf⟩ :=
        h.2 ((stepRel_circleSlot_iff μ _ _).2 ⟨y.1, hr, rfl⟩)
      · obtain ⟨_, hf, -⟩ | ⟨d, rfl, hr'⟩ := hj
        · exact hf.elim
        · exact post'.circle.injective he ▸ hr'
      · exact hf.elim
  have hks' : ∀ l (y : Fin D.numCrossings × Fin 4),
      (MovieStep.saddle E b').stepRel.circleSlot (M.circle l) (Prod.map M.crossing id y) ↔
      (MovieStep.saddle D b).stepRel.slotCircle y l := fun l y => by
    have hback : post'.crossing (M.crossing y.1) = pre.crossing.symm y.1 :=
      pre.crossing.injective ((hc y.1).trans (pre.crossing.apply_symm_apply y.1).symm)
    have h := hks (post.circle l) (pre.crossing.symm y.1, y.2)
    constructor
    · intro hr
      obtain ⟨j, hj, he⟩ | ⟨d, -, hf⟩ :=
        h.1 ((stepRel_circleSlot_iff ν _ _).2 ⟨M.crossing y.1, hr, hback⟩)
      · obtain ⟨_, hf, -⟩ | ⟨d, rfl, hr'⟩ := hj
        · exact hf.elim
        · obtain rfl : j = l := (post.circle.injective he).symm
          have e : ((pre.crossing (pre.crossing.symm y.1), y.2) : Fin D.numCrossings × Fin 4) = y :=
            Prod.ext (pre.crossing.apply_symm_apply y.1) rfl
          exact e ▸ hr'
      · exact hf.elim
    · intro hr
      obtain ⟨d, hd', he⟩ := (stepRel_circleSlot_iff ν _ _).1 (h.2 (.inl ⟨l, .inr
        ⟨y.1, (pre.crossing.apply_symm_apply y.1).symm, hr⟩, rfl⟩))
      obtain rfl : d = M.crossing y.1 := post'.crossing.injective (he.trans hback.symm)
      exact hd'
  have hinj : Function.Injective (Prod.map M.crossing id :
      Fin D.numCrossings × Fin 4 → Fin E.numCrossings × Fin 4) :=
    M.crossing.injective.prodMap Function.injective_id
  have hrw : ∀ y : Fin D.numCrossings × Fin 4,
      b'.rewire (Prod.map M.crossing id (b.rewire y)) = Prod.map M.crossing id y := fun y => by
    obtain ⟨z, rfl⟩ : ∃ z, D.edge z = y := ⟨D.edge y, D.edge_edge y⟩
    have hNinj : Function.Injective (Prod.map N.crossing id :
        Fin E.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4) :=
      N.crossing.injective.prodMap Function.injective_id
    have hNM : ∀ w : Fin D.numCrossings × Fin 4,
        (Prod.map N.crossing id (Prod.map M.crossing id w) : Fin D.numCrossings × Fin 4) = w :=
      fun w => Prod.ext (hc w.1) rfl
    refine hNinj (Eq.trans ?_ (hNM (D.edge z)).symm)
    refine Eq.trans (congrArg (Prod.map N.crossing id) (congrArg b'.rewire (M.edge_eq z))) ?_
    exact (N.edge_eq (Prod.map M.crossing id z)).trans (congrArg D.edge (hNM z))
  have hend : ∀ y : Fin D.numCrossings × Fin 4,
      b'.IsEndPlace (.inl (Prod.map M.crossing id y)) ↔ b.IsEndPlace (.inl y) := fun y => by
    rw [b'.isEndPlace_inl_iff, b.isEndPlace_inl_iff, or_comm (b := ∃ k,
      (MovieStep.saddle D b).stepRel.circleSlot k y)]
    refine or_congr (not_congr ⟨fun e => ?_, fun e => ?_⟩) (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
    · exact hinj (b'.rewire.injective ((hrw y).trans e.symm))
    · have := hrw y
      rwa [e] at this
    · rintro ⟨k, hk⟩; exact ⟨_, (hsk' y k).1 hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨k, rfl⟩ := N.circle.surjective k
      exact ⟨k, (hsk' y k).2 hk⟩
    · rintro ⟨l, hl'⟩
      obtain ⟨l, rfl⟩ := M.circle.surjective l
      exact ⟨l, (hks' l y).1 hl'⟩
    · rintro ⟨l, hl'⟩; exact ⟨_, (hks' l y).2 hl'⟩
  refine ⟨hc, ?_, ?_, fun k hk => ?_⟩
  · rintro (y | l)
    · exact (hend y).trans (b.isSidePlace_inl_iff y).symm
    · refine Iff.trans (b'.isEndPlace_inr_iff (M.circle l)) (Iff.trans ?_
        (b.isSidePlace_inr_iff l).symm)
      exact ⟨fun h k => by
          obtain ⟨k, rfl⟩ := N.circle.surjective k
          exact fun hk => h k ((hcircle l k).2 hk),
        fun h l' hl' => h _ ((hcircle l l').1 hl')⟩
  · rintro (y | l')
    · obtain ⟨z, rfl⟩ : ∃ z : Fin D.numCrossings × Fin 4, Prod.map M.crossing id z = y :=
        ⟨Prod.map M.crossing.symm id y, Prod.ext (M.crossing.apply_symm_apply y.1) rfl⟩
      have e : N.point (.inl (Prod.map M.crossing id z)) = .inl z :=
        congrArg Sum.inl (Prod.ext (hc z.1) rfl)
      exact (b'.isSidePlace_inl_iff _).trans
        ((hend z).trans (iff_of_eq (congrArg b.IsEndPlace e.symm)))
    · refine Iff.trans (b'.isSidePlace_inr_iff l') (Iff.trans ?_
        (b.isEndPlace_inr_iff (N.circle l')).symm)
      exact ⟨fun h l hl' => h _ ((hcircle l l').2 hl'), fun h k hk => by
        obtain ⟨l, rfl⟩ := M.circle.surjective k
        exact h l ((hcircle l l').1 hk)⟩
  · obtain ⟨l, hl', -⟩ := b.exists_point_of_not_isEndPlace hk
    obtain ⟨l', hl''⟩ := N.circle.surjective k
    subst hl''
    obtain ⟨-, -, he⟩ := (hcircle l l').2 ⟨fun e => hk (.inl e), fun e => hk (.inr e), hl'⟩
    rw [hl']
    exact congrArg N.point he

end DressedStep

end Canon.LinkHomology

end
