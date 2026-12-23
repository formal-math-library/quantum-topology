import Canon.Geometry.Manifold.Bordism.OpenClosed.Pairing
import Canon.Lemmas.Bordism.GeneratorShapes

noncomputable section

universe u

open OpenClosedObject OpenClosedGenerator

namespace OpenClosedPairingSanity

/-- The uncoloured object with sequence `l`. -/
abbrev obj (l : List (Fin 2)) : OpenClosedObject Unit := ofSeq l.get

/-- A realiser of a generator has a connected representative. -/
theorem exists_connected {g : OpenClosedGenerator}
    {f : Hom.{u} (ofSeq g.sourceSeq.get) (ofSeq g.targetSeq.get)} (h : g.IsRealisedBy f) :
    ∃ P : HomRep.{u} _ _, Quot.mk _ P = f ∧ ConnectedSpace P.cob.carrier :=
  h.exists_connectedSpace

end OpenClosedPairingSanity

open OpenClosedPairingSanity

namespace OpenClosedCobordismCategory

variable {C : OpenClosedCobordismCategory.{u, 0} Unit}

/-- Characterisation: the `Δ_A` factor of an open copairing joins the end of the left output
interval (position `1`) to the start of the right one (position `2`) by an arc of `∂₁`
(`σ_{Δ_A}(1) = 2`).
Catalogue: qt-con-open-copairing. -/
theorem IsOpenCopairing.exists_arc {f : Hom.{u} (obj []) (obj [1, 1])}
    (hf : C.IsOpenCopairing f) :
    ∃ (η : Hom.{u} (obj []) (obj [1])) (d : Hom.{u} (obj [1]) (obj [1, 1])), C.comp η d = f ∧
      ∃ P : HomRep.{u} (obj [1]) (obj [1, 1]), Quot.mk _ P = d ∧ ∃ a b : P.cob.faces.face 1,
        (∃ hq, P.chart ⟨(obj [1]).intervalPoint 1 1, hq⟩ = a) ∧
        (∃ hq, P.chart ⟨(obj [1]).intervalPoint 2 0, hq⟩ = b) ∧
        ConnectedComponents.mk a = ConnectedComponents.mk b := by
  obtain ⟨η, d, -, ⟨P, hP, -, hσ⟩, rfl⟩ := hf
  obtain ⟨a, b, ha, hb, hab, -⟩ := hσ ⟨⟨1, by decide⟩, by decide⟩
  exact ⟨η, d, rfl, P, hP, a, b, ha, hb, hab⟩

/-- Characterisation: the `η_A` factor of an open copairing is connected.
Catalogue: qt-con-open-copairing. -/
theorem IsOpenCopairing.exists_connected_cup {f : Hom.{u} (obj []) (obj [1, 1])}
    (hf : C.IsOpenCopairing f) :
    ∃ (η : Hom.{u} (obj []) (obj [1])) (d : Hom.{u} (obj [1]) (obj [1, 1])), C.comp η d = f ∧
      ∃ P : HomRep.{u} (obj []) (obj [1]), Quot.mk _ P = η ∧ ConnectedSpace P.cob.carrier := by
  obtain ⟨η, d, hη, -, rfl⟩ := hf
  obtain ⟨P, hP, hc⟩ := exists_connected hη
  exact ⟨η, d, rfl, P, hP, hc⟩

/-- Characterisation: the `μ_C` factor of a closed pairing is connected (a pair of pants joining the
two input circles, not two discs).
Catalogue: qt-con-closed-pairing. -/
theorem IsClosedPairing.exists_connected_mul {f : Hom.{u} (obj [0, 0]) (obj [])}
    (hf : C.IsClosedPairing f) :
    ∃ (m : Hom.{u} (obj [0, 0]) (obj [0])) (e : Hom.{u} (obj [0]) (obj [])), C.comp m e = f ∧
      ∃ P : HomRep.{u} (obj [0, 0]) (obj [0]), Quot.mk _ P = m ∧ ConnectedSpace P.cob.carrier := by
  obtain ⟨m, e, hm, -, rfl⟩ := hf
  obtain ⟨P, hP, hc⟩ := exists_connected hm
  exact ⟨m, e, rfl, P, hP, hc⟩

/-- Characterisation: the `ε_C` factor of a closed pairing is connected.
Catalogue: qt-con-closed-pairing. -/
theorem IsClosedPairing.exists_connected_cap {f : Hom.{u} (obj [0, 0]) (obj [])}
    (hf : C.IsClosedPairing f) :
    ∃ (m : Hom.{u} (obj [0, 0]) (obj [0])) (e : Hom.{u} (obj [0]) (obj [])), C.comp m e = f ∧
      ∃ P : HomRep.{u} (obj [0]) (obj []), Quot.mk _ P = e ∧ ConnectedSpace P.cob.carrier := by
  obtain ⟨m, e, -, he, rfl⟩ := hf
  obtain ⟨P, hP, hc⟩ := exists_connected he
  exact ⟨m, e, rfl, P, hP, hc⟩

/-- Characterisation: the `Δ_C` factor of a closed copairing is connected.
Catalogue: qt-con-closed-copairing. -/
theorem IsClosedCopairing.exists_connected_comul {f : Hom.{u} (obj []) (obj [0, 0])}
    (hf : C.IsClosedCopairing f) :
    ∃ (η : Hom.{u} (obj []) (obj [0])) (d : Hom.{u} (obj [0]) (obj [0, 0])), C.comp η d = f ∧
      ∃ P : HomRep.{u} (obj [0]) (obj [0, 0]), Quot.mk _ P = d ∧ ConnectedSpace P.cob.carrier := by
  obtain ⟨η, d, -, hd, rfl⟩ := hf
  obtain ⟨P, hP, hc⟩ := exists_connected hd
  exact ⟨η, d, rfl, P, hP, hc⟩

/-- Characterisation: the `η_C` factor of a closed copairing is connected.
Catalogue: qt-con-closed-copairing. -/
theorem IsClosedCopairing.exists_connected_cup {f : Hom.{u} (obj []) (obj [0, 0])}
    (hf : C.IsClosedCopairing f) :
    ∃ (η : Hom.{u} (obj []) (obj [0])) (d : Hom.{u} (obj [0]) (obj [0, 0])), C.comp η d = f ∧
      ∃ P : HomRep.{u} (obj []) (obj [0]), Quot.mk _ P = η ∧ ConnectedSpace P.cob.carrier := by
  obtain ⟨η, d, hη, -, rfl⟩ := hf
  obtain ⟨P, hP, hc⟩ := exists_connected hη
  exact ⟨η, d, rfl, P, hP, hc⟩

/-- Non-instance (of `2Cob^closed`): the zipper factor of a closed window has a representative with
non-empty coloured boundary `∂₁` (half of the window), so it is not purely closed.
Catalogue: qt-def-closed-window. -/
theorem IsClosedWindow.exists_zipper_not_isPurelyClosed {f : Hom.{u} (obj [0]) (obj [0])}
    (hf : C.IsClosedWindow f) :
    ∃ (z : Hom.{u} (obj [0]) (obj [1])) (w : Hom.{u} (obj [1]) (obj [0])), C.comp z w = f ∧
      ∃ P : HomRep.{u} (obj [0]) (obj [1]), Quot.mk _ P = z ∧ ¬ P.IsPurelyClosed := by
  obtain ⟨z, w, ⟨P, hP, -, hσ⟩, -, rfl⟩ := hf
  obtain ⟨a, -, -, -, -, -⟩ := hσ ⟨⟨1, by decide⟩, by decide⟩
  exact ⟨z, w, rfl, P, hP, fun h => IsEmpty.false (self := h) a⟩

/-- Non-instance (of `2Cob^closed`): the cozipper factor of a closed window has a representative
with non-empty coloured boundary `∂₁` (the other half of the window).
Catalogue: qt-def-closed-window. -/
theorem IsClosedWindow.exists_cozipper_not_isPurelyClosed {f : Hom.{u} (obj [0]) (obj [0])}
    (hf : C.IsClosedWindow f) :
    ∃ (z : Hom.{u} (obj [0]) (obj [1])) (w : Hom.{u} (obj [1]) (obj [0])), C.comp z w = f ∧
      ∃ P : HomRep.{u} (obj [1]) (obj [0]), Quot.mk _ P = w ∧ ¬ P.IsPurelyClosed := by
  obtain ⟨z, w, -, ⟨P, hP, -, hσ⟩, rfl⟩ := hf
  obtain ⟨a, -, -, -, -, -⟩ := hσ ⟨⟨0, by decide⟩, by decide⟩
  exact ⟨z, w, rfl, P, hP, fun h => IsEmpty.false (self := h) a⟩

/-- Characterisation: a closed window is cut along a single interval (its middle object is purely
open of length `1`).
Catalogue: qt-def-closed-window. -/
theorem IsClosedWindow.exists_factor_interval {f : Hom.{u} (obj [0]) (obj [0])}
    (hf : C.IsClosedWindow f) :
    ∃ (y : OpenClosedObject Unit) (z : Hom.{u} (obj [0]) y) (w : Hom.{u} y (obj [0])),
      C.comp z w = f ∧ (∀ j, y.seq j = 1) ∧ y.length = 1 := by
  obtain ⟨z, w, -, -, rfl⟩ := hf
  refine ⟨obj [1], z, w, rfl, ?_, rfl⟩
  decide

end OpenClosedCobordismCategory

namespace OpenClosedObject

/-- `2Cob^ext_{O→C}[k, l]` is the hom-set from a purely open object of length `k` to a
purely closed object of length `l`.
Catalogue: qt-not-2cob-ext-o-c-n-m-open-closed-cobordisms-with-purely-open-sou. -/
theorem OpenToClosedHom.eq_hom_isPurelyOpen_isPurelyClosed (k l : ℕ) :
    ∃ x y : OpenClosedObject Unit, OpenToClosedHom.{u} k l = Hom.{u} x y ∧ (∀ j, x.seq j = 1) ∧
      (∀ j, y.seq j = 0) ∧ x.length = k ∧ y.length = l :=
  ⟨_, _, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- The cozipper `ı* : A → C` lives in `2Cob^ext_{O→C}[1, 1]`.
Catalogue: qt-not-2cob-ext-o-c-n-m-open-closed-cobordisms-with-purely-open-sou. -/
theorem OpenToClosedHom.one_one_eq_cozipper :
    OpenToClosedHom.{u} 1 1 =
      Hom.{u} (ofSeq cozipper.sourceSeq.get) (ofSeq cozipper.targetSeq.get) := by
  have h₀ : (ofSeq fun _ : Fin 1 => (1 : Fin 2)) = ofSeq cozipper.sourceSeq.get := by
    show ofSeq (k := 1) _ = ofSeq (k := 1) _
    congr 1
    funext j
    fin_cases j
    rfl
  have h₁ : (ofSeq fun _ : Fin 1 => (0 : Fin 2)) = ofSeq cozipper.targetSeq.get := by
    show ofSeq (k := 1) _ = ofSeq (k := 1) _
    congr 1
    funext j
    fin_cases j
    rfl
  exact congrArg₂ (fun x y => Hom.{u} x y) h₀ h₁

/-- Degenerate: `2Cob^ext_{O→C}[0, 0]` is the endomorphism set of the empty object `()` (no end is
excluded).
Catalogue: qt-not-2cob-ext-o-c-n-m-open-closed-cobordisms-with-purely-open-sou. -/
theorem OpenToClosedHom.zero_zero_eq_end_empty :
    OpenToClosedHom.{u} 0 0 = Hom.{u} (obj []) (obj []) := by
  have h : ∀ i : Fin 2, (ofSeq fun _ : Fin 0 => i) = obj [] := fun i => by
    show ofSeq (k := 0) _ = ofSeq (k := 0) _
    congr 1
    funext j
    exact j.elim0
  exact congrArg₂ (fun x y => Hom.{u} x y) (h 1) (h 0)

end OpenClosedObject

