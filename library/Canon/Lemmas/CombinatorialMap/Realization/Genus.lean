/-
The genus of the surface of a combinatorial map.
-/
import Canon.CombinatorialMap.Surface
import Canon.Lemmas.CombinatorialMap.Realization.LabelledTriangles
import Canon.Lemmas.Links3.CombinatorialMap.CyclicCover
import Canon.Lemmas.Links3.CombinatorialMap.SameCycle
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangulation
import Canon.Lemmas.Surface.IdealRealization.ModelPattern
import Canon.Lemmas.Surface.IdealRealization.TruncatedType
import Canon.Lemmas.Surface.KernelCovering.Basic
import Canon.Lemmas.Surface.TypeGenus

/-!
# The genus of a combinatorial map is the genus of its surface

The genus of a combinatorial map is defined by the Euler characteristic of its cells. Here the
surface is glued from the triangles of the barycentric subdivision, and shown to be a closed
oriented surface of this genus.

## Main results

* `CombinatorialMapB.hasGenus_iff_isOfType`: a map has genus `g` exactly when its surface is a
  closed surface of genus `g`.
-/

open Surface

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

theorem sideLeTwo_flagSide : SideLeTwo M.flagSide :=
  sideLeTwo_of_injOn Prod.snd fun p q h h' => by
    rcases eq_or_eq_flagChange h' with h1 | ⟨h1, -⟩
    · exact h1
    · rw [h1, snd_flagChange] at h
      simp at h

theorem exists_flagSide (e : Fin 3 × D) : ∃ x k, M.flagSide x k = e :=
  ⟨(e.2, true), e.1 + 1, Prod.ext (flagCorner_add true e.1) rfl⟩

theorem exists_ne_flagSide (p : (D × Bool) × Fin 3) :
    ∃ q, q ≠ p ∧ M.flagSide q.1 q.2 = M.flagSide p.1 p.2 := by
  refine ⟨(M.flagChange (flagCorner p.1.2 (p.2 + 2)) p.1,
    flagCorner (!p.1.2) (flagCorner p.1.2 (p.2 + 2)) + 1), fun h => ?_,
    flagSide_flagChange rfl (flagCorner_add _ _)⟩
  have := congrArg (fun p => p.1.2) h
  rw [snd_flagChange] at this
  simp at this

/-- The cell at a corner of a triangle of the barycentric subdivision. -/
def cornerCell (x : D × Bool) : Fin 3 → V ⊕ E ⊕ F
  | 0 => Sum.inl (M.vert x.1)
  | 1 => Sum.inr (Sum.inl (M.edge x.1))
  | 2 => Sum.inr (Sum.inr (M.flagFace x))

variable {M}

theorem cornerCell_flagChange {i j : Fin 3} (h : i ≠ j) (x : D × Bool) :
    M.cornerCell (M.flagChange i x) j = M.cornerCell x j := by
  match j with
  | 0 => exact congrArg Sum.inl (vert_flagChange h x)
  | 1 => exact congrArg (fun e => Sum.inr (Sum.inl e)) (edge_flagChange h x)
  | 2 => exact congrArg (fun f => Sum.inr (Sum.inr f)) (flagFace_flagChange h x)

/-- A corner of a triangle in the glued space. -/
def cornerClass (M : CombinatorialMapB D V E F) (j : Fin 3) (x : D × Bool) :
    Quot (CornerGlued M.flagSide) :=
  Quot.mk _ (x, flagCorner x.2 j)

theorem cornerClass_flagChange {i j : Fin 3} (h : i ≠ j) (x : D × Bool) :
    M.cornerClass j (M.flagChange i x) = M.cornerClass j x := by
  have key : ∀ (b : Bool) (i j : Fin 3), i ≠ j →
      flagCorner b (flagCorner b j + 2) = i ∧ flagCorner (!b) (flagCorner (!b) j + 2 + 2) = i ∨
      flagCorner (!b) (flagCorner (!b) j + 2) = i ∧ flagCorner b (flagCorner b j + 2 + 2) = i := by
    decide
  have hne : ∀ k l : Fin 3, (x, k) ≠ (M.flagChange i x, l) := fun k l h => by
    have := congrArg (fun p => p.1.2) h
    simp [snd_flagChange] at this
  unfold cornerClass
  rw [snd_flagChange]
  rcases key x.2 i j h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (Quot.sound ⟨hne _ _, (flagSide_flagChange h1 h2).symm⟩).symm
  · exact Quot.sound ⟨(hne _ _).symm, flagSide_flagChange h2 h1⟩

theorem cornerClass_eq {j : Fin 3} {x y : D × Bool} (h : M.cornerCell x j = M.cornerCell y j) :
    M.cornerClass j x = M.cornerClass j y := by
  have key : ∀ i : Fin 3, i ≠ j → ∀ x : D × Bool, M.cornerClass j (M.flagChange i x) =
      M.cornerClass j x := fun i hi x => cornerClass_flagChange hi x
  match j with
  | 0 =>
    have h2 : ∀ x : D × Bool, M.cornerClass 0 x = M.cornerClass 0 (x.1, true) := by
      rintro ⟨d, _ | _⟩
      · exact key 2 (by decide) (d, true)
      · rfl
    rw [h2 x, h2 y]
    refine Published3.SameCycle.apply_eq_of_sameCycle (q := fun d => M.cornerClass 0 (d, true))
      (fun d => ?_) ((M.vert_eq_iff _ _).1 (Sum.inl_injective h))
    exact (h2 (M.rot d, false)).symm.trans (key 1 (by decide) (d, true))
  | 1 =>
    have h2 : ∀ x : D × Bool, M.cornerClass 1 x = M.cornerClass 1 (x.1, true) := by
      rintro ⟨d, _ | _⟩
      · exact key 2 (by decide) (d, true)
      · rfl
    rw [h2 x, h2 y]
    rcases (M.edge_eq_iff _ _).1 (Sum.inl_injective (Sum.inr_injective h)) with h | h
    · rw [h]
    · rw [h]
      exact (key 0 (by decide) (x.1, true)).symm.trans (h2 (M.flip x.1, false))
  | 2 =>
    have h2 : ∀ x : D × Bool, ∃ d, M.cornerClass 2 x = M.cornerClass 2 (d, true) ∧
        M.flagFace x = M.face d := by
      rintro ⟨d, _ | _⟩
      · exact ⟨M.flip d, (key 0 (by decide) (d, false)).symm, rfl⟩
      · exact ⟨d, rfl, rfl⟩
    obtain ⟨d, hd, hd'⟩ := h2 x
    obtain ⟨e, he, he'⟩ := h2 y
    rw [hd, he]
    refine Published3.SameCycle.apply_eq_of_sameCycle (q := fun d => M.cornerClass 2 (d, true))
      (fun d => ?_) ((M.face_eq_iff _ _).1 (hd'.symm.trans
        ((Sum.inr_injective (Sum.inr_injective h)).trans he')))
    exact (key 1 (by decide) (M.flip d, false)).trans (key 0 (by decide) (d, true))

/-- The vertices of the barycentric subdivision are the cells. -/
theorem card_quot_cornerGlued_flagSide (M : CombinatorialMapB D V E F) :
    Nat.card (Quot (CornerGlued M.flagSide)) = Nat.card V + (Nat.card E + Nat.card F) := by
  have := Finite.of_surjective _ M.vert_surjective
  have := Finite.of_surjective _ M.edge_surjective
  have := Finite.of_surjective _ M.face_surjective
  rw [← Nat.card_sum, ← Nat.card_sum]
  refine card_quot_eq_of_forall (fun p => M.cornerCell p.1 (flagCorner p.1.2 p.2)) ?_ ?_ ?_
  · have h5 : ∀ m : Fin 3, m + 2 + 1 = m ∧ m + 2 ≠ m := by decide
    rintro ⟨x, k⟩ ⟨y, m⟩ ⟨hne, h⟩
    rcases eq_or_eq_flagChange h with h | ⟨h1, h2⟩
    · exact absurd h hne
    · have h3 : flagCorner x.2 k = flagCorner (!x.2) m := by
        have := (flagCorner_eq _ _ _ h2).2
        rwa [(h5 _).1] at this
      have h4 : flagCorner x.2 (k + 2) ≠ flagCorner x.2 k := fun h =>
        (h5 k).2 ((flagCorner x.2).injective h)
      show M.cornerCell x (flagCorner x.2 k) = M.cornerCell y (flagCorner y.2 m)
      have h1 : y = M.flagChange (flagCorner x.2 (k + 2)) x := h1
      rw [h1, snd_flagChange, ← h3, cornerCell_flagChange h4]
  · have h3 : ∀ a : Fin 3, flagCorner true a = a := by decide
    rintro (v | e | f)
    · obtain ⟨d, rfl⟩ := M.vert_surjective v
      exact ⟨((d, true), 0), by simp only [h3]; rfl⟩
    · obtain ⟨d, rfl⟩ := M.edge_surjective e
      exact ⟨((d, true), 1), by simp only [h3]; rfl⟩
    · obtain ⟨d, rfl⟩ := M.face_surjective f
      exact ⟨((d, true), 2), by simp only [h3]; rfl⟩
  · rintro ⟨x, k⟩ ⟨y, m⟩ h
    have hj : flagCorner x.2 k = flagCorner y.2 m := by
      dsimp only at h
      generalize flagCorner x.2 k = i at h
      generalize flagCorner y.2 m = j at h
      match i, j with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 2, 2 => rfl
      | 0, 1 => cases h
      | 0, 2 => cases h
      | 1, 0 => cases h
      | 1, 2 => cases h
      | 2, 0 => cases h
      | 2, 1 => cases h
    dsimp only at h
    rw [← hj] at h
    have h1 := cornerClass_eq h
    unfold cornerClass at h1
    rw [flagCorner_flagCorner, hj, flagCorner_flagCorner] at h1
    exact Quot.eqvGen_exact h1

theorem faceLinked_flagChange (i : Fin 3) (x : D × Bool) :
    FaceLinked M.flagSide (M.flagChange i x) x :=
  ⟨flagCorner (!x.2) i + 1, flagCorner x.2 i + 1,
    flagSide_flagChange (flagCorner_add _ _) (flagCorner_add _ _)⟩

/-- The surface is connected when the darts are joined. -/
theorem connectedSpace_idealRealization (d₀ : D)
    (h : ∀ d, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d₀ = d) :
    ConnectedSpace (IdealRealization M.flagSide) := by
  have : Std.Symm (FaceLinked M.flagSide) := ⟨fun x y ⟨k, l, h⟩ => ⟨l, k, h.symm⟩⟩
  have hsymm : ∀ {x y}, Relation.ReflTransGen (FaceLinked M.flagSide) x y →
      Relation.ReflTransGen (FaceLinked M.flagSide) y x := fun h => Std.Symm.symm _ _ h
  have hstep : ∀ d b, Relation.ReflTransGen (FaceLinked M.flagSide) (d, b) (d, true) := by
    rintro d (_ | _)
    · exact .single (faceLinked_flagChange 2 (d, true))
    · exact .refl
  have key : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ d,
      Relation.ReflTransGen (FaceLinked M.flagSide) (s d, true) (d, true) := fun s hs => by
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      intro d
      rcases hs with rfl | rfl
      · exact (hsymm (hstep _ false)).tail (faceLinked_flagChange 1 (d, true))
      · exact (hsymm (hstep _ false)).tail (faceLinked_flagChange 0 (d, true))
    | one => exact fun d => .refl
    | mul s t _ _ ih ih' => exact fun d => (ih _).trans (ih' d)
    | inv s _ ih =>
      intro d
      have := hsymm (ih (s⁻¹ d))
      rwa [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
  refine IdealRealization.connectedSpace_of_faceLinked (d₀, true) fun x => ?_
  obtain ⟨s, hs, hd⟩ := h x.1
  exact (hstep x.1 x.2).trans (hd ▸ key s hs d₀)

/-- The genus of the surface. -/
theorem exists_isOfType_realization [Nonempty D]
    (h : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') :
    ∃ g : ℕ, Surface.IsOfType M.Realization g 0 0 ∧ M.HasGenus g := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have := connectedSpace_idealRealization d₀ (h d₀)
  have := Fintype.ofFinite D
  have := Finite.of_surjective _ M.edge_surjective
  have hs := M.sideLeTwo_flagSide
  have : Fact (SideLeTwo M.flagSide) := ⟨hs⟩
  obtain ⟨g, hg, hcount⟩ := IdealRealization.exists_isOfType hs M.exists_flagSide
    M.exists_ne_flagSide
  obtain ⟨K, _, _, _, o, V', T, U, lam, hK, hT2, hbd, hKg, -, hside, -⟩ :=
    IdealRealization.exists_closedTriangulation M.exists_flagSide (fun x k hb => by
      obtain ⟨q, hq, hq'⟩ := M.exists_ne_flagSide (x, k)
      exact hq (hb q hq')) hg
  refine ⟨g, hKg.of_homeomorph ?_, ⟨d₀⟩, h, ?_⟩
  · have e := T.toHomeomorph
    rw [hside] at e
    exact e.symm.trans M.closedRealizationHomeomorph
  · rw [card_quot_cornerGlued_flagSide] at hcount
    have h2 := Published3.CombinatorialMap.NormalMulticurve.card_eq_two_mul_card M
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcount
    rw [← Nat.card_eq_fintype_card (α := D)] at hcount
    omega

theorem HasGenus.unique {g g' : ℕ} (h : M.HasGenus g) (h' : M.HasGenus g') : g = g' := by
  have := h.2.2
  have := h'.2.2
  omega

theorem component_flagChange (i : Fin 3) (x : D × Bool) :
    M.component (M.flagChange i x).1 = M.component x.1 := by
  have key : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ d, M.component (s d) = M.component d :=
    fun s hs d => Quotient.sound' ⟨⟨s, hs⟩, rfl⟩
  have hr : M.rot ∈ Subgroup.closure {M.rot, M.flip} := Subgroup.subset_closure (by simp)
  match i with
  | 0 => exact key _ (Subgroup.subset_closure (by simp)) x.1
  | 1 =>
    obtain ⟨e, _ | _⟩ := x
    · exact key _ (inv_mem hr) e
    · exact key _ hr e
  | 2 => rfl

/-- The component of a point of the surface. -/
def pointComponent (M : CombinatorialMapB D V E F) : M.Realization → M.Component :=
  FlagSpace.desc (fun x _ => M.component x.1) fun i x _ _ => component_flagChange i x

theorem isLocallyConstant_pointComponent (M : CombinatorialMapB D V E F) :
    IsLocallyConstant M.pointComponent := by
  let : TopologicalSpace M.Component := ⊥
  have : DiscreteTopology M.Component := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).2
    (FlagSpace.continuous_desc _ fun _ => continuous_const)

/-- A combinatorial map has genus `g` exactly when its surface is a closed surface of genus `g`. -/
theorem hasGenus_iff_isOfType (M : CombinatorialMapB D V E F) (g : ℕ) :
    M.HasGenus g ↔ Surface.IsOfType M.Realization g 0 0 := by
  constructor
  · intro h
    obtain ⟨hD, hconn, -⟩ := id h
    obtain ⟨g', hg', h'⟩ := exists_isOfType_realization hconn
    rwa [h.unique h']
  · intro h
    have := h.pathConnectedSpace
    obtain ⟨p⟩ := this.nonempty
    obtain ⟨x, t, -⟩ := FlagSpace.exists_mk p
    have : Nonempty D := ⟨x.1⟩
    obtain ⟨g', hg', h'⟩ := exists_isOfType_realization fun d d' => by
      obtain ⟨⟨s, hs⟩, hd⟩ := Quotient.exact' (M.isLocallyConstant_pointComponent
        |>.apply_eq_of_preconnectedSpace (FlagSpace.mk _ (d', true) t) (FlagSpace.mk _ (d, true) t))
      exact ⟨s, hs, hd⟩
    rwa [h.genus_unique hg']

end CombinatorialMapB
