/-
The point is a connected object of the bordism category of signed points.
-/
import Canon.CategoryTheory.Monoidal.ConnectedObject
import Canon.QT.Bordism.Combinatorial

/-!
# The point is connected

In the category of signed points and the arcs between them an object that is isomorphic to the
positive point has one point: the positive point has no automorphism but the identity, and two
positive points could be exchanged.

## Main results

* `ComplementaryLemmas.ConnectedPoint.isConnectedObject_plusPt`: the positive point is a connected object.
-/

open CategoryTheory MonoidalCategory Bordism.Combinatorial OrientedPoints OneCob

namespace ComplementaryLemmas.ConnectedPoint

/-- An isomorphism has no circles. -/
theorem circles_hom {X Y : OrientedPoints} (f : X ≅ Y) : Hom.circles f.hom = 0 := by
  have h := congrArg Hom.circles f.hom_inv_id
  change Multiset.card (NormalForm.comp (toNF f.hom) (toNF f.inv)).closed =
    Multiset.card (NormalForm.ofEquiv (Equiv.refl X.Pt)).closed at h
  simp only [NormalForm.comp, toNF, NormalForm.ofEquiv, Multiset.card_add,
    Multiset.card_replicate, Multiset.card_zero] at h
  omega

/-- The positive point has no automorphism but the identity. -/
theorem eq_refl (f : plusPt ≅ plusPt) : f = Iso.refl _ := by
  have h : Subsingleton (plusPt.Head plusPt) := by
    refine ⟨?_⟩
    rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact Bool.noConfusion hx
    · exact Bool.noConfusion hx
    · exact Bool.noConfusion hy
    · exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim (α := Fin 1) x y))
  exact Iso.ext (Hom.ext' (Equiv.ext fun _ => Subsingleton.elim _ _)
    ((circles_hom f).trans (circles_hom (Iso.refl _)).symm))

/-- The arc of a bijection that starts at the positive point `x` ends at the image of `x`. -/
theorem headPt_arc {M N : OrientedPoints} (e : M.Pt ≃ N.Pt)
    (he : IsOneManifold M N (NormalForm.ofEquiv e)) {x : M.Pt} (hx : M.sign x = true) :
    headPt ((ofNF (NormalForm.ofEquiv e) he).arc (.inl ⟨x, hx⟩)) = .inr (e x) := by
  have h₁ : ∀ p (h : M.role N p = false), headPt (toHead p h) = p := by
    rintro (p | p) h <;> rfl
  have h₂ : partner (NormalForm.ofEquiv e) he (.inl x) ≠ .inl x ∧ (NormalForm.ofEquiv e).part.rel
      (.inl x) (partner (NormalForm.ofEquiv e) he (.inl x)) = true :=
    Fintype.choose_spec (fun q : M.Pt ⊕ N.Pt =>
      q ≠ .inl x ∧ (NormalForm.ofEquiv e).part.rel (.inl x) q = true) _
  refine (h₁ _ _).trans ?_
  change partner (NormalForm.ofEquiv e) he (.inl x) = _
  generalize partner (NormalForm.ofEquiv e) he (.inl x) = q at h₂
  obtain ⟨hq, h⟩ := h₂
  rcases q with y | y
  · exact (hq (congrArg Sum.inl (beq_iff_eq.1 h).symm)).elim
  · exact congrArg Sum.inr (e.eq_symm_apply.1 (beq_iff_eq.1 h)).symm

/-- An object isomorphic to the positive point has no two positive points. -/
theorem eq_of_sign_eq {X : OrientedPoints} (f : plusPt ≅ X) {x y : X.Pt} (hx : X.sign x = true)
    (hy : X.sign y = true) : x = y := by
  let a : X ≅ X := isoOfEquiv (Equiv.swap x y) fun z => by
    rcases eq_or_ne z x with rfl | hx'
    · rw [Equiv.swap_apply_left, hx, hy]
    rcases eq_or_ne z y with rfl | hy'
    · rw [Equiv.swap_apply_right, hx, hy]
    · rw [Equiv.swap_apply_of_ne_of_ne hx' hy']
  have ha : a = Iso.refl _ := by
    have h₁ := eq_refl (f ≪≫ a ≪≫ f.symm)
    have h₂ := congrArg (fun i => f.symm ≪≫ i ≪≫ f) h₁
    simpa using h₂
  have h₁ := congrArg (fun i : X ≅ X => headPt (i.hom.arc (.inl ⟨x, hx⟩))) ha
  have h₂ := (headPt_arc (Equiv.swap x y) _ hx).symm.trans (h₁.trans (headPt_arc (.refl _) _ hx))
  exact (Sum.inr_injective h₂).symm.trans (Equiv.swap_apply_left x y)

/-- Every point of an object isomorphic to the positive point is positive. -/
theorem sign_eq_true {X : OrientedPoints} (f : plusPt ≅ X) (z : X.Pt) : X.sign z = true := by
  by_contra hz
  let t : plusPt.Tail X := .inl ⟨(0 : Fin 1), rfl⟩
  let t' : plusPt.Tail X := .inr ⟨z, Bool.eq_false_of_not_eq_true hz⟩
  have h : f.hom.arc t ≠ f.hom.arc t' := fun h => Sum.inl_ne_inr (f.hom.arc.injective h)
  generalize f.hom.arc t = u, f.hom.arc t' = u' at h
  rcases u with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact Bool.noConfusion hx
  rcases u' with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact Bool.noConfusion hy
  · exact h (congrArg Sum.inr (Subtype.ext (eq_of_sign_eq f hx hy)))

/-- The positive point is a connected object. -/
theorem isConnectedObject_plusPt : IsConnectedObject plusPt := by
  have he : ∀ A : OrientedPoints, IsEmpty A.Pt → Nonempty (A ≅ 𝟙_ OrientedPoints) := fun A _ =>
    ⟨isoOfEquiv (N := unitPts) (Equiv.equivOfIsEmpty A.Pt Empty) fun x => isEmptyElim x⟩
  refine ⟨⟨fun f => ?_⟩, fun A B ⟨f⟩ => ?_⟩
  · rcases f.hom.arc (.inl ⟨(0 : Fin 1), rfl⟩) with ⟨x, hx⟩ | ⟨x, _⟩
    exacts [Bool.noConfusion hx, x.elim]
  · by_contra h
    rw [not_or] at h
    obtain ⟨a⟩ := not_isEmpty_iff.1 fun hA => h.1 (he A hA)
    obtain ⟨b⟩ := not_isEmpty_iff.1 fun hB => h.2 (he B hB)
    exact Sum.inl_ne_inr (eq_of_sign_eq f (sign_eq_true f (.inl a)) (sign_eq_true f (.inr b)))

end ComplementaryLemmas.ConnectedPoint
