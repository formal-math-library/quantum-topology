/-
Lasagna diagrams without input balls in foam homology.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FoamCategories.Lasagna.DrawnExamples
import Canon.Lemmas.KhovanovStudies.EmptyLink.Value
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.EmptyClass
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.Lasagna.GlTwo.Split.View
import Canon.Lemmas.Lasagna.TwoHandle.KhR.EmptyUnit
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam

/-!
# Diagrams without input balls

In every lasagna algebra a ball whose link is empty may be filled with nothing, if it is labelled by
the value of the empty diagram.  In an algebra of foam homology over a field this value is the class
of the empty foam.  So the value of a diagram without input balls is what the movies of its surface,
seen as a cobordism from the empty link, make of that class.

## Main results

* `ComplementaryLemmas.FoamUnit.of_evaluate_fill`: a ball filled with nothing.
* `ComplementaryLemmas.FoamUnit.coe_reading_unitClass`: the value of the empty diagram.
* `ComplementaryLemmas.FoamUnit.exists_reading_noInputs`: **diagrams without input balls.**
-/

open scoped DirectSum
open Lasagna FoamCat FoamCat.DrawnExamples
open KhovanovStudies.LasagnaAlgebra (emptyUnit emptyUnit_mem_part emptyUnit_ne_zero
  exists_eq_smul_emptyUnit splitMul_emptyUnit)

noncomputable section

namespace ComplementaryLemmas.FoamUnit

set_option maxSynthPendingDepth 3

variable {N : ℕ}

section theory

variable {R : Type} [CommRing R] (A : Theory.{0} R N)

/-- The bidegree of the value of the empty diagram. -/
private theorem degree_noBalls :
    Diagram.noBalls.surface.degree N (fun i : Empty => (i.elim : ℤ × ℤ)) = (0, 0) := by
  have : IsEmpty Diagram.noBalls.surface.carrier := by
    rw [Diagram.noBalls_carrier]
    infer_instance
  simp [Surface.degree, AlgebraicTopology.eulerCharacteristic_of_isEmpty]

/-- The value of the empty diagram has bidegree `(0, 0)`. -/
theorem exists_of_eq_unitClass : ∃ v : A.space emptySphereLink (0, 0),
    DirectSum.of (fun q => A.space emptySphereLink q) (0, 0) v = A.unitClass := by
  have key : ∀ (d : ℤ × ℤ) (y : A.space emptySphereLink d), d = (0, 0) →
      ∃ v : A.space emptySphereLink (0, 0),
        DirectSum.of (fun q => A.space emptySphereLink q) (0, 0) v =
          DirectSum.of (fun q => A.space emptySphereLink q) d y := by
    rintro _ y rfl
    exact ⟨y, rfl⟩
  exact key _ _ degree_noBalls

/-- The only ball, as one more than none. -/
private def oneBall : Option Empty ≃ Unit where
  toFun _ := ()
  invFun _ := none
  left_inv i := by
    rcases i with _ | i
    exacts [rfl, i.elim]
  right_inv _ := rfl

variable {A} {v : A.space emptySphereLink (0, 0)}
  (hv : DirectSum.of (fun q => A.space emptySphereLink q) (0, 0) v = A.unitClass)

include hv in
/-- **A ball filled with nothing**: where the link of a ball is empty, the diagram without that ball
has the value that the diagram has if the ball is labelled by the value of the empty diagram. -/
theorem of_evaluate_fill {κ : Type} [Fintype κ] [LinearOrder κ] {L : κ → SphereLink}
    {T : SphereLink} (E : Diagram (fun i : Option κ => i.elim emptySphereLink L) T)
    (D : Diagram L T) (hb : ∀ i, D.ball i = E.ball (some i)) (hS : D.surface = E.surface)
    (d : κ → ℤ × ℤ) (w : ∀ i, A.space (L i) (d i)) :
    letI := optionOrder κ
    DirectSum.of (fun q => A.space T q) (D.surface.degree N d) (A.evaluate D d w) =
      DirectSum.of (fun q => A.space T q)
        (E.surface.degree N fun i : Option κ => i.elim (0, 0) d)
        (A.evaluate E (fun i : Option κ => i.elim (0, 0) d) fun i => match i with
          | none => v
          | some j => w j) := by
  let := optionOrder κ
  refine (A.of_evaluate_eq_of_insertion_outer Diagram.noBalls E D
    ⟨fun i => i.elim, fun j _ _ => by rw [Sum.elim_inr, hb],
      by simp [hS, Diagram.noBalls, Surface.empty], by simp [hS, Diagram.noBalls, Surface.empty],
      by simp [hS, Diagram.noBalls, Surface.empty]⟩ d w).trans ?_
  have key : ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p = (0, 0) →
      DirectSum.of (fun q => A.space emptySphereLink q) (0, 0) v =
        DirectSum.of (fun q => A.space emptySphereLink q) p y →
      DirectSum.of (fun q => A.space T q) (E.surface.degree N fun i : Option κ => i.elim p d)
          (A.evaluate E (fun i : Option κ => i.elim p d) fun i => match i with
            | none => y
            | some j => w j) =
        DirectSum.of (fun q => A.space T q)
          (E.surface.degree N fun i : Option κ => i.elim (0, 0) d)
          (A.evaluate E (fun i : Option κ => i.elim (0, 0) d) fun i => match i with
            | none => v
            | some j => w j) := by
    rintro _ y rfl h
    rw [DirectSum.of_injective _ h]
  exact key _ _ degree_noBalls hv

include hv in
/-- The only ball of a diagram, with the empty link, filled with nothing. -/
theorem of_evaluate_fill_one {T : SphereLink} (E : Diagram (fun _ : Unit => emptySphereLink) T)
    (D : Diagram (fun i : Empty => (i.elim : SphereLink)) T) (hS : D.surface = E.surface) :
    DirectSum.of (fun q => A.space T q) (D.surface.degree N fun i : Empty => i.elim)
        (A.evaluate D (fun i : Empty => i.elim) fun i => i.elim) =
      DirectSum.of (fun q => A.space T q) (E.surface.degree N fun _ => (0, 0))
        (A.evaluate E (fun _ => (0, 0)) fun _ => v) := by
  let := optionOrder Empty
  obtain ⟨E', -, hS', hval⟩ := A.exists_renamed E oneBall
    (L' := fun i : Option Empty => i.elim emptySphereLink fun i : Empty => i.elim) fun i => by
      rcases i with _ | i
      exacts [rfl, i.elim]
  refine (of_evaluate_fill hv E' D (fun i => i.elim) (hS.trans hS'.symm) _ _).trans
    (hval (fun _ => (0, 0)) (fun _ => v) _ _ (fun i => ?_) (fun i => ?_) fun i j _ h =>
      (lt_irrefl _ h).elim)
  · rcases i with _ | i
    exacts [rfl, i.elim]
  · rcases i with _ | i
    exacts [HEq.rfl, i.elim]

/-- A diagram with one ball, with the empty link, has the same surface without that ball. -/
theorem exists_noInputs {T : SphereLink} (E : Diagram (fun _ : Unit => emptySphereLink) T) :
    ∃ D : Diagram (fun i : Empty => (i.elim : SphereLink)) T, D.surface = E.surface :=
  ⟨{ ball := fun i => i.elim
     surface := E.surface
     disjoint' := fun i => i.elim
     inter_image' := fun i => i.elim
     crosses' := fun i => i.elim
     image_subset' := fun i => i.elim
     carrier_subset' := E.carrier_subset'
     crosses_standard' := E.crosses_standard'
     boundary_eq' := by
      rw [E.boundary_eq']
      simp }, rfl⟩

/-- Two balls of radius `1/4` about the centres of the balls of a split diagram, without surface. -/
private def twoBalls : Diagram (fun _ : Bool => emptySphereLink) emptySphereLink :=
  have hd : Disjoint (Ball.affine (splitCentre false) (1 / 4) (by norm_num)).image
      (Ball.affine (splitCentre true) (1 / 4) (by norm_num)).image := by
    rw [show splitCentre false = -sideCentre from GlTwo.splitCentre_not true]
    exact disjoint_affine
  Diagram.ofBalls (fun _ => rfl) (fun b => Ball.affine (splitCentre b) (1 / 4) (by norm_num))
    (fun i j hij => by
      cases i <;> cases j
      exacts [(hij rfl).elim, hd, hd.symm, (hij rfl).elim])
    fun b => affine_subset_ball (GlTwo.norm_splitCentre b).le

include hv in
/-- Two balls without surface multiply the value of the empty diagram with itself to itself. -/
private theorem of_evaluate_twoBalls :
    DirectSum.of (fun q => A.space emptySphereLink q) (twoBalls.surface.degree N fun _ => (0, 0))
        (A.evaluate twoBalls (fun _ => (0, 0)) fun _ => v) =
      DirectSum.of (fun q => A.space emptySphereLink q) (0, 0) v := by
  let := optionOrder Unit
  let e : Option Unit ≃ Bool :=
    { toFun := fun i => i.elim false fun _ => true
      invFun := fun b => if b then some () else none
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  obtain ⟨E, hb, hS, hval⟩ := A.exists_renamed twoBalls e
    (L' := fun i : Option Unit => i.elim emptySphereLink fun _ => emptySphereLink)
    (by rintro (_ | _) <;> rfl)
  let D : Diagram (fun _ : Unit => emptySphereLink) emptySphereLink :=
    Diagram.ofBalls (fun _ => rfl) (fun _ => twoBalls.ball true)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim) fun _ => twoBalls.image_subset' true
  refine (hval (fun _ => (0, 0)) (fun _ => v) _ _ (fun i => ?_) (fun i => ?_)
    fun i j _ _ => ?_).symm.trans ((of_evaluate_fill hv E D (fun i => (hb (some i)).symm) hS.symm
      (fun _ => (0, 0)) fun _ => v).symm.trans
      ((of_evaluate_fill_one hv D Diagram.noBalls rfl).symm.trans hv.symm))
  · rcases i with _ | i <;> rfl
  · rcases i with _ | i <;> rfl
  · rcases i with _ | i <;> simp

end theory

section foam

variable {k : Type} [Field k] {A : Theory.{0} k N}

/-- Equal classes of a link have equal readings. -/
private theorem coe_reading_eq {X : DrawnLink} {K : SphereLink}
    (e : ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p))
    {d q : ℤ × ℤ} {y : A.space K d} {x : A.space K q}
    (h : DirectSum.of (fun p => A.space K p) d y = DirectSum.of (fun p => A.space K p) q x) :
    (e d y).1 = (e q x).1 := by
  rcases (DFinsupp.single_eq_single_iff _ _ _ _).1 h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · rw [eq_of_heq h]
  · simp

/-- The value of the empty diagram is not zero. -/
theorem unitClass_ne_zero (hA : IsFoamKhRAlgebra A) : A.unitClass ≠ 0 := by
  have h : 0 < Module.finrank k (A.space emptySphereLink (0, 0)) := by
    rw [KhovanovStudies.EmptyLink.finrank_space hA, if_pos rfl]
    exact one_pos
  have := Module.nontrivial_of_finrank_pos h
  obtain ⟨x, hx⟩ := exists_ne (0 : A.space emptySphereLink (0, 0))
  exact A.unitClass_ne_zero hx

/-- The product of the class of the empty foam with itself, for diagrams side by side. -/
private theorem isSplitProduct_smul_emptyUnit (hU : IsSplitUnion empty empty empty) (c : k) :
    IsSplitProduct N k (c • emptyUnit N k) (c • emptyUnit N k) ((c * c) • emptyUnit N k) := by
  have hs : IsSideBySide GlFoam.Witness.emptyDiagram GlFoam.Witness.emptyDiagram
      GlFoam.Witness.emptyDiagram := hU.2.2.2.1
  have hD : GlFoam.Witness.emptyDiagram.IsUncoloured := empty.uncoloured
  have hu := emptyUnit_mem_part N k
  have h := FurtherProofs.SplitProduct.isSplitProduct_splitMul N k hs hD hD hD
    (Submodule.smul_mem _ c hu) (Submodule.smul_mem _ c hu)
  rwa [map_smul, map_smul, LinearMap.smul_apply, splitMul_emptyUnit hD, smul_smul] at h

/-- The class of the empty foam is its own product with itself, for diagrams side by side. -/
theorem isSplitProduct_emptyUnit (hU : IsSplitUnion empty empty empty) :
    IsSplitProduct N k (emptyUnit N k) (emptyUnit N k) (emptyUnit N k) := by
  simpa using isSplitProduct_smul_emptyUnit (N := N) hU (1 : k)

/-- **The value of the empty diagram is the class of the empty foam**, if straight split diagrams
put foams side by side. -/
theorem coe_reading_unitClass (hU : IsSplitUnion empty empty empty)
    (e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p))
    (h : ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
      (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
      (hZ : IsVerticalLink T Z.link) (E : Diagram L T), IsSplitUnion X Y Z → IsStraightSplit E →
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)) (z : KhR N k Z.diagram),
        IsSplitProduct N k (e X _ hX _ (v false)).1 (e Y _ hY _ (v true)).1 z →
          (e Z T hZ _ (A.evaluate E d v)).1 = z)
    (hA0 : A.unitClass ≠ 0) {v : A.space emptySphereLink (0, 0)}
    (hv : DirectSum.of (fun q => A.space emptySphereLink q) (0, 0) v = A.unitClass)
    (hK : IsVerticalLink emptySphereLink empty.link) :
    (e empty _ hK (0, 0) v).1 = emptyUnit N k := by
  obtain ⟨c, hc⟩ := exists_eq_smul_emptyUnit N k (e empty _ hK (0, 0) v).1
  have h1 := (coe_reading_eq (e empty _ hK) (of_evaluate_twoBalls hv)).symm.trans
    (h empty empty empty (fun _ => emptySphereLink) emptySphereLink hK hK hK twoBalls hU
      ⟨fun _ _ _ => rfl, by simp [twoBalls, Diagram.ofBalls, Surface.empty]⟩ (fun _ => (0, 0))
      (fun _ => v) _ (by rw [hc]; exact isSplitProduct_smul_emptyUnit hU c))
  rw [hc] at h1 ⊢
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hc
    exact hA0 (by rw [← hv, (e empty _ hK (0, 0)).map_eq_zero_iff.1 (Subtype.ext hc), map_zero])
  have h2 : c * c = c := smul_left_injective k (emptyUnit_ne_zero N k) h1.symm
  rw [mul_left_cancel₀ hc0 (h2.trans (mul_one c).symm), one_smul]

/-- **Diagrams without input balls.**  Identifications with the homology of drawn links, under which
diagrams with one ball that are cobordisms in a shell act by the maps of movies, send the value of a
diagram without input balls to what the movies of its surface, seen as a cobordism from the empty
link, make of the class of the empty foam. -/
theorem exists_reading_noInputs (hU : IsSplitUnion empty empty empty) (hA : IsFoamKhRAlgebra A) :
    ∃ e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
        ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p),
      (∀ (X Y : DrawnLink) (K K' : SphereLink) (hK : IsVerticalLink K X.link)
        (hK' : IsVerticalLink K' Y.link) (S : Knot.LinkCobordism X.link Y.link)
        (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) (E : Diagram (fun _ : Unit => K) K'),
        IsOrientedShellOver E S → IsMovieMap N k X Y S f → ∀ p (x : A.space K p),
          (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1) ∧
      ∀ (Y : DrawnLink) (K : SphereLink) (hK : IsVerticalLink K Y.link)
        (S : Knot.LinkCobordism empty.link Y.link)
        (f : KhR N k empty.diagram →ₗ[k] KhR N k Y.diagram)
        (E : Diagram (fun _ : Unit => emptySphereLink) K)
        (D : Diagram (fun i : Empty => (i.elim : SphereLink)) K), D.surface = E.surface →
        IsOrientedShellOver E S → IsMovieMap N k empty Y S f →
          (e Y K hK _ (A.evaluate D (fun i => i.elim) fun i => i.elim)).1 = f (emptyUnit N k) := by
  have hA0 := unitClass_ne_zero hA
  obtain ⟨e, -, h, he⟩ := hA
  obtain ⟨v, hv⟩ := exists_of_eq_unitClass A
  have hO : IsVerticalLink emptySphereLink empty.link := isVerticalLink_empty empty.link rfl
  refine ⟨e, he, fun Y K hK S f E D hS hE hf =>
    (coe_reading_eq (e Y K hK) (of_evaluate_fill_one hv E D hS)).trans ?_⟩
  rw [he empty Y _ K hO hK S f E hE hf (0, 0) v, coe_reading_unitClass hU e h hA0 hv hO]

end foam

end ComplementaryLemmas.FoamUnit

end
