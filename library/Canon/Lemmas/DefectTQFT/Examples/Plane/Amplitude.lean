import Canon.Lemmas.DefectTQFT.Examples.Plane.Composite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.Basic

/-!
# The amplitudes of colourings

The amplitude of a bordism between two states is the product of the weights of its points times
the number of colourings that restrict to the two states.  It is the identity on cylinders,
matrix multiplication under gluing, the product under disjoint union and the same on equivalent
bordisms.

## Main definitions

* `DefectTQFT.ColourModel.amplitude`: the amplitude.
* `DefectTQFT.ColourModel.amplitudeHom`: the amplitude of a morphism.
* `DefectTQFT.ColourModel.pairStates`: the states of a disjoint union.
-/

open Finset CategoryTheory

noncomputable section

universe u

namespace DefectTQFT.ColourModel

open StratifiedComplex Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M N R M' N' : DefectObj D} {X : Type} [Inhabited X]

/-- The state at the incoming end. -/
def inState (W : Prebordism M N) (f : Colouring W.complex X) : State M X :=
  State.ofFun M fun v => f.toFun (W.inMap v)

/-- The state at the outgoing end. -/
def outState (W : Prebordism M N) (f : Colouring W.complex X) : State N X :=
  State.ofFun N fun v => f.toFun (W.outMap v)

/-- The number of colourings with the two states. -/
def numColourings (W : Prebordism M N) (φ : State M X) (ψ : State N X) : ℕ :=
  Nat.card {f : Colouring W.complex X // inState W f = φ ∧ outState W f = ψ}

variable {k : Type} [Field k] (w : D.Label 0 → k)

/-- The weights of the points times the number of colourings with the two states. -/
def amplitude (W : Prebordism M N) (φ : State M X) (ψ : State N X) : k :=
  pointWeight w W.complex * numColourings W φ ψ

/-- A low vertex of the incoming end goes to one. -/
theorem isLow_inMap {W : Prebordism M N} (hW : W.HasEnds) {v : ℕ} (hv : IsLow M.complex {v}) :
    IsLow W.complex {W.inMap v} := by
  refine (isLow_congr ?_).2 hv
  rw [← image_singleton W.inMap, hW.label_in _ hv.mem_faces]

/-- A low vertex of the outgoing end goes to one. -/
theorem isLow_outMap {W : Prebordism M N} (hW : W.HasEnds) {v : ℕ} (hv : IsLow N.complex {v}) :
    IsLow W.complex {W.outMap v} := by
  refine (isLow_congr ?_).2 hv
  rw [← image_singleton W.outMap, hW.label_out _ hv.mem_faces]

section Cylinder

/-- A colouring of a cylinder has one colour over each vertex. -/
theorem toFun_cylinder (f : Colouring (cylinder M).complex X) (p : ℕ) :
    f.toFun p = (cylinderEquiv M f).toFun (p / 3) :=
  congrFun (congrArg Colouring.toFun ((cylinderEquiv M).symm_apply_apply f).symm) p

/-- The colourings of a cylinder read at the levels. -/
theorem ofFun_cylinder (f : Colouring (cylinder M).complex X) {t : ℕ} (ht : t < 3) :
    State.ofFun M (fun v => f.toFun (3 * v + t)) = cylinderEquiv M f := by
  refine (State.ofFun_congr fun v _ => ?_).trans (State.ofFun_toFun _)
  rw [toFun_cylinder, show (3 * v + t) / 3 = v by omega]

open Classical in
/-- The cylinder is the identity. -/
theorem amplitude_cylinder (φ ψ : State M X) :
    amplitude w (cylinder M) φ ψ = if φ = ψ then 1 else 0 := by
  have hcount : numColourings (cylinder M) φ ψ = if φ = ψ then 1 else 0 := by
    rw [numColourings, Nat.card_congr ((cylinderEquiv M).subtypeEquiv
      (q := fun θ => θ = φ ∧ θ = ψ) fun f => ?_)]
    · split_ifs with h
      · subst h
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext (a.2.1.trans b.2.1.symm)⟩, ⟨φ, rfl, rfl⟩⟩
      · exact @Nat.card_of_isEmpty _ ⟨fun a => h (a.2.1.symm.trans a.2.2)⟩
    · rw [show inState (cylinder M) f = cylinderEquiv M f from ofFun_cylinder f (t := 0) (by omega),
        show outState (cylinder M) f = cylinderEquiv M f from ofFun_cylinder f (t := 2) (by omega)]
  rw [amplitude, hcount, show (cylinder M).complex = prism M.complex from rfl, pointWeight_prism,
    one_mul]
  split_ifs <;> simp

end Cylinder

section Composite

variable {W : Prebordism M N} {V : Prebordism N R} (hW : W.HasEnds) (hV : V.HasEnds)
  (hWF : W.complex.Frontier) (hVF : V.complex.Frontier)

include hW hV hWF hVF in
/-- Gluing multiplies the matrices of amplitudes. -/
theorem amplitude_comp [Fintype (State N X)] [Finite X] (φ : State M X) (χ : State R X) :
    amplitude w (W.comp V) φ χ = ∑ ψ, amplitude w W φ ψ * amplitude w V ψ χ := by
  have hcount : numColourings (W.comp V) φ χ =
      ∑ ψ, numColourings W φ ψ * numColourings V ψ χ := by
    have hin : ∀ f : Colouring (W.comp V).complex X, inState (W.comp V) f =
        inState W (compEquiv hW hV hWF hVF f).1.1 := fun f => State.ofFun_congr fun v hv =>
      (if_pos (isLow_inMap hW hv)).symm
    have hout : ∀ f : Colouring (W.comp V).complex X, outState (W.comp V) f =
        outState V (compEquiv hW hV hWF hVF f).1.2 := fun f => State.ofFun_congr fun v hv =>
      (if_pos (isLow_outMap hV hv)).symm
    have e₁ := (compEquiv hW hV hWF hVF (X := X)).subtypeEquiv
      (p := fun f => inState (W.comp V) f = φ ∧ outState (W.comp V) f = χ)
      (q := fun ab => inState W ab.1.1 = φ ∧ outState V ab.1.2 = χ)
      fun f => by rw [hin, hout]
    let e₂ : {ab : {ab : Colouring W.complex X × Colouring V.complex X //
          ∀ u, IsLow N.complex {u} → ab.1.toFun (W.outMap u) = ab.2.toFun (V.inMap u)} //
          inState W ab.1.1 = φ ∧ outState V ab.1.2 = χ} ≃
        Σ ψ, {a : Colouring W.complex X // inState W a = φ ∧ outState W a = ψ} ×
          {b : Colouring V.complex X // inState V b = ψ ∧ outState V b = χ} :=
      { toFun := fun x => ⟨outState W x.1.1.1, ⟨x.1.1.1, x.2.1, rfl⟩, ⟨x.1.1.2,
          State.ofFun_congr fun u hu => (x.1.2 u hu).symm, x.2.2⟩⟩
        invFun := fun y => ⟨⟨(y.2.1.1, y.2.2.1), fun u hu => by
          have h := congrArg (fun θ => θ.toFun u) (y.2.1.2.2.trans y.2.2.2.1.symm)
          simpa only [outState, inState, State.ofFun_apply _ hu] using h⟩, y.2.1.2.1, y.2.2.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun ⟨ψ, ⟨a, ha, hψ⟩, ⟨b, hb⟩⟩ => by
          subst hψ
          rfl }
    rw [numColourings, Nat.card_congr (e₁.trans e₂), Nat.card_sigma]
    exact sum_congr rfl fun ψ _ => Nat.card_prod _ _
  rw [amplitude, hcount, pointWeight_comp hW hV, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun ψ _ => ?_
  simp only [amplitude, Nat.cast_mul]
  ring

end Composite

section Invariance

/-- An isomorphism relative to the ends keeps the amplitudes. -/
theorem amplitude_eq_of_isoRelEnds {W W' : Prebordism M N} (hW : W.HasEnds)
    (hWF : W.complex.Frontier) (hWF' : W'.complex.Frontier) (h : W.IsoRelEnds W') (φ : State M X)
    (ψ : State N X) : amplitude w W φ ψ = amplitude w W' φ ψ := by
  obtain ⟨e, hein, heout⟩ := h
  have ends : ∀ {E : DefectObj D} {g g' : ℕ → ℕ}, e.Fixes E.complex.faces g g' →
      (∀ v, IsLow E.complex {v} → IsLow W.complex {g v}) → ∀ f : Colouring W'.complex X,
        State.ofFun E (fun v => (f.transport e hWF).toFun (g v)) =
          State.ofFun E fun v => f.toFun (g' v) := by
    intro E g g' hfix hlow f
    refine State.ofFun_congr fun v hv => ?_
    have hmark : ∀ r : ℕ → ℕ, markPoint r {v} (Pi.single v 1) = Pi.single (r v) (1 : ℝ) := by
      intro r
      funext q
      rcases eq_or_ne (r v) q with rfl | hq
      · simp [markPoint, filter_singleton]
      · simp [markPoint, filter_singleton, hq, Ne.symm hq]
    obtain ⟨x, hx, hex⟩ := hfix {v} hv.mem_faces (Pi.single v 1)
      (fun a => by rcases eq_or_ne a v with rfl | ha <;> simp [*]) (by simp)
    rw [hmark] at hx hex
    obtain rfl : x = vertexPoint (hlow v hv).mem_vertices := Subtype.ext hx
    exact Colouring.transport_toFun e hWF f (hlow v hv) hex
  simp only [amplitude, numColourings, pointWeight_eq_of_iso w e]
  refine congrArg (fun m : ℕ => pointWeight w W'.complex * (m : k)) (Nat.card_congr
    ((Colouring.equivOfIso e hWF hWF').symm.subtypeEquiv fun f => ?_))
  obtain ⟨g, rfl⟩ := (Colouring.equivOfIso e hWF hWF').surjective f
  rw [Equiv.symm_apply_apply]
  exact and_congr
    (Iff.of_eq (congrArg (· = φ) (ends hein (fun v hv => isLow_inMap hW hv) g)))
    (Iff.of_eq (congrArg (· = ψ) (ends heout (fun v hv => isLow_outMap hW hv) g)))

open Classical in
/-- Collars do not change the amplitudes. -/
theorem amplitude_collared [Finite X] (W : DefectBordism M N) (φ : State M X) (ψ : State N X) :
    amplitude w W.toPrebordism.collared φ ψ = amplitude w W.toPrebordism φ ψ := by
  have := Fintype.ofFinite (State M X)
  have := Fintype.ofFinite (State N X)
  show amplitude w (((cylinder M).comp W.toPrebordism).comp (cylinder N)) φ ψ = _
  rw [amplitude_comp w ((hasEnds_cylinder M).comp W.hasEnds) (hasEnds_cylinder N)
    ((DefectBordism.cylinder M).comp W).frontier (DefectBordism.cylinder N).frontier,
    sum_eq_single ψ (fun θ _ hθ => by rw [amplitude_cylinder, if_neg hθ, mul_zero])
      (fun h => absurd (mem_univ _) h), amplitude_cylinder, if_pos rfl, mul_one,
    amplitude_comp w (hasEnds_cylinder M) W.hasEnds (DefectBordism.cylinder M).frontier W.frontier,
    sum_eq_single φ (fun θ _ hθ => by rw [amplitude_cylinder, if_neg (Ne.symm hθ), zero_mul])
      (fun h => absurd (mem_univ _) h), amplitude_cylinder, if_pos rfl, one_mul]

/-- Equivalent bordisms have the same amplitudes. -/
theorem amplitude_eq_of_equivalent [Finite X] {W W' : DefectBordism M N} (h : W.Equivalent W')
    (φ : State M X) (ψ : State N X) :
    amplitude w W.toPrebordism φ ψ = amplitude w W'.toPrebordism φ ψ := by
  rw [← amplitude_collared, ← amplitude_collared (W := W')]
  exact amplitude_eq_of_isoRelEnds w
    (((hasEnds_cylinder M).comp W.hasEnds).comp (hasEnds_cylinder N))
    (((DefectBordism.cylinder M).comp W).comp (DefectBordism.cylinder N)).frontier
    (((DefectBordism.cylinder M).comp W').comp (DefectBordism.cylinder N)).frontier h φ ψ

variable [Finite X]

/-- The amplitude of a morphism. -/
def amplitudeHom (F : M ⟶ N) (φ : State M X) (ψ : State N X) : k :=
  Quotient.lift (fun W : DefectBordism M N => amplitude w W.toPrebordism φ ψ)
    (fun _ _ h => amplitude_eq_of_equivalent w h φ ψ) F

theorem amplitudeHom_toHom (W : DefectBordism M N) (φ : State M X) (ψ : State N X) :
    amplitudeHom w W.toHom φ ψ = amplitude w W.toPrebordism φ ψ :=
  rfl

open Classical in
/-- The identity has the identity matrix. -/
theorem amplitudeHom_id (φ ψ : State M X) :
    amplitudeHom w (𝟙 M) φ ψ = if φ = ψ then 1 else 0 := by
  rw [← DefectBordism.toHom_cylinder, amplitudeHom_toHom]
  exact amplitude_cylinder w φ ψ

/-- Composition multiplies the matrices. -/
theorem amplitudeHom_comp [Fintype (State N X)] (F : M ⟶ N) (G : N ⟶ R) (φ : State M X)
    (χ : State R X) :
    amplitudeHom w (F ≫ G) φ χ = ∑ ψ, amplitudeHom w F φ ψ * amplitudeHom w G ψ χ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq F
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq G
  rw [DefectBordism.toHom_comp]
  simp only [amplitudeHom_toHom]
  exact amplitude_comp w W.hasEnds V.hasEnds W.frontier V.frontier φ χ

end Invariance

section Tensor

/-- The states of a disjoint union are the pairs of states. -/
def pairStates (M M' : DefectObj D) : State (M.tensor M') X ≃ State M X × State M' X :=
  unionEquiv M.frontier M'.frontier

/-- The first part of a state at a low vertex. -/
theorem pairStates_fst (θ : State (M.tensor M') X) {v : ℕ} (hv : IsLow M.complex {v}) :
    (pairStates M M' θ).1.toFun v = θ.toFun (2 * v) :=
  if_pos hv

/-- The second part of a state at a low vertex. -/
theorem pairStates_snd (θ : State (M.tensor M') X) {v : ℕ} (hv : IsLow M'.complex {v}) :
    (pairStates M M' θ).2.toFun v = θ.toFun (2 * v + 1) :=
  if_pos hv

/-- The low vertices of a disjoint union are those of the parts. -/
theorem isLow_tensor_cases {v : ℕ} (hv : IsLow (M.tensor M').complex {v}) :
    (∃ a, IsLow M.complex {a} ∧ v = 2 * a) ∨ ∃ a, IsLow M'.complex {a} ∧ v = 2 * a + 1 := by
  rcases isLow_union_cases hv with h | h
  · obtain ⟨a, ha, rfl⟩ := exists_of_isLow_map_singleton (injOn_two_mul _) h
    exact Or.inl ⟨a, ha, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := exists_of_isLow_map_singleton (injOn_two_mul_add_one _) h
    exact Or.inr ⟨a, ha, rfl⟩

/-- States of a disjoint union with the same parts are equal. -/
theorem pairStates_eq {θ : State (M.tensor M') X} {φ : State M X} {φ' : State M' X}
    (h : ∀ v, IsLow M.complex {v} → θ.toFun (2 * v) = φ.toFun v)
    (h' : ∀ v, IsLow M'.complex {v} → θ.toFun (2 * v + 1) = φ'.toFun v) :
    pairStates M M' θ = (φ, φ') :=
  Prod.ext (Colouring.ext_low fun v hv => (pairStates_fst θ hv).trans (h v hv))
    (Colouring.ext_low fun v hv => (pairStates_snd θ hv).trans (h' v hv))

/-- Disjoint union multiplies the amplitudes. -/
theorem amplitude_tensor (W : DefectBordism M N) (V : DefectBordism M' N')
    (φ : State (M.tensor M') X) (ψ : State (N.tensor N') X) :
    amplitude w (W.toPrebordism.tensor V.toPrebordism) φ ψ =
      amplitude w W.toPrebordism (pairStates M M' φ).1 (pairStates N N' ψ).1 *
        amplitude w V.toPrebordism (pairStates M M' φ).2 (pairStates N N' ψ).2 := by
  let e := unionEquiv (X := X) W.frontier V.frontier
  have key : ∀ {A B : DefectObj D} (g h : ℕ → ℕ) (θ : State (A.tensor B) X)
      (f : Colouring (W.toPrebordism.tensor V.toPrebordism).complex X),
      (∀ v, IsLow A.complex {v} → IsLow W.complex {g v}) →
      (∀ v, IsLow B.complex {v} → IsLow V.complex {h v}) →
      (State.ofFun (A.tensor B)
          (fun v => f.toFun (if v % 2 = 0 then 2 * g (v / 2) else 2 * h (v / 2) + 1)) = θ ↔
        State.ofFun A (fun v => (e f).1.toFun (g v)) = (pairStates A B θ).1 ∧
          State.ofFun B (fun v => (e f).2.toFun (h v)) = (pairStates A B θ).2) := by
    intro A B g h θ f hg hh
    rw [← (pairStates A B).injective.eq_iff, ← Prod.ext_iff
      (x := (State.ofFun A fun v => (e f).1.toFun (g v),
        State.ofFun B fun v => (e f).2.toFun (h v)))
      (y := pairStates A B θ)]
    refine Iff.of_eq (congrArg (· = pairStates A B θ)
      (pairStates_eq (fun v hv => ?_) fun v hv => ?_))
    · rw [State.ofFun_apply _ hv, State.ofFun_apply _ ((isLow_congr ?_).2 hv), ite_two_mul]
      · exact (if_pos (hg v hv)).symm
      · rw [← image_singleton (fun v => 2 * v),
          show (A.tensor B).complex.label (image (fun v => 2 * v) {v}) = _ from
            (Sub.union_left _ _).label_eq _ ((mem_faces_map (injOn_two_mul _)).2
              ⟨_, hv.mem_faces, rfl⟩),
          label_map_image (injOn_two_mul _) (subset_vertexFinset hv.mem_faces)]
    · rw [State.ofFun_apply _ hv, State.ofFun_apply _ ((isLow_congr ?_).2 hv), ite_two_mul_add_one]
      · exact (if_pos (hh v hv)).symm
      · rw [← image_singleton (fun v => 2 * v + 1),
          show (A.tensor B).complex.label (image (fun v => 2 * v + 1) {v}) = _ from
            (Sub.union_right_of_disjoint (disjoint_map_two _ _)).label_eq _
              ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨_, hv.mem_faces, rfl⟩),
          label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hv.mem_faces)]
  have hcount : numColourings (W.toPrebordism.tensor V.toPrebordism) φ ψ =
      numColourings W.toPrebordism (pairStates M M' φ).1 (pairStates N N' ψ).1 *
        numColourings V.toPrebordism (pairStates M M' φ).2 (pairStates N N' ψ).2 := by
    rw [numColourings, numColourings, numColourings, ← Nat.card_prod]
    refine Nat.card_congr ((e.subtypeEquiv (q := fun ab : Colouring _ X × Colouring _ X =>
        (inState W.toPrebordism ab.1 = (pairStates M M' φ).1 ∧
            outState W.toPrebordism ab.1 = (pairStates N N' ψ).1) ∧
          inState V.toPrebordism ab.2 = (pairStates M M' φ).2 ∧
            outState V.toPrebordism ab.2 = (pairStates N N' ψ).2) fun f => ?_).trans
      (Equiv.subtypeProdEquivProd (p := fun a => inState W.toPrebordism a = (pairStates M M' φ).1 ∧
          outState W.toPrebordism a = (pairStates N N' ψ).1)
        (q := fun b => inState V.toPrebordism b = (pairStates M M' φ).2 ∧
          outState V.toPrebordism b = (pairStates N N' ψ).2)))
    exact (and_congr (key W.inMap V.inMap φ f (fun v hv => isLow_inMap W.hasEnds hv)
      fun v hv => isLow_inMap V.hasEnds hv) (key W.outMap V.outMap ψ f
        (fun v hv => isLow_outMap W.hasEnds hv) fun v hv => isLow_outMap V.hasEnds hv)).trans
      and_and_and_comm
  rw [amplitude, amplitude, amplitude, hcount, Nat.cast_mul,
    show (W.toPrebordism.tensor V.toPrebordism).complex =
      (W.complex.map (2 * ·)).union (V.complex.map (2 * · + 1)) from rfl, pointWeight_union,
    show W.toPrebordism.complex = W.complex from rfl,
    show V.toPrebordism.complex = V.complex from rfl]
  ring

end Tensor

end DefectTQFT.ColourModel

end
