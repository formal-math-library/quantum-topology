/-
Two-sheeted evenly covered points: fibre counts, and the quotient by an involution; charts on
subspaces.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Evenly covered points with two sheets

General facts about Mathlib's `IsEvenlyCovered` used for double (branched) coverings.

* `IsEvenlyCovered.natCard_fiber`: the fibre over an evenly covered point has as many points as
  the model fibre.
* `IsEvenlyCovered.eventually`: points near an evenly covered point are evenly covered.
* `isOpenMap_of_involution`, `isEvenlyCovered_fin_two_of_involution`: a quotient map whose fibres
  are the orbits of a continuous involution of a Hausdorff space is open, and evenly covers, with
  two sheets, the image of every point that the involution moves.

Two constructions on partial homeomorphisms, used to restrict a branched covering over a part of
its base and to glue branched coverings given over the members of an open cover of the base:

* `BranchedCover.chartOnSubtype`: a partial homeomorphism `e` of a space `X`, cut down to an open
  set `W` contained in a subset `S`, as a partial homeomorphism of the subspace `S`.
* `BranchedCover.chartOfSubtype`: a partial homeomorphism of an open subspace `U` of `X`, as a
  partial homeomorphism of `X`.
-/

open Set Topology

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- The fibre over an evenly covered point has the cardinality of the model fibre. -/
theorem IsEvenlyCovered.natCard_fiber {I : Type*} [TopologicalSpace I] {f : M → X} {x : X}
    (h : IsEvenlyCovered f x I) : Nat.card (f ⁻¹' {x}) = Nat.card I :=
  Nat.card_congr h.fiberHomeomorph.symm.toEquiv

/-- A point with fewer or more than two preimages is not evenly covered with two sheets. -/
theorem not_isEvenlyCovered_fin_two_of_natCard_ne {f : M → X} {x : X}
    (h : Nat.card (f ⁻¹' {x}) ≠ 2) : ¬ IsEvenlyCovered f x (Fin 2) := fun h' =>
  h (by simpa using h'.natCard_fiber)

/-- If `x` is evenly covered, then so is every point of some neighbourhood of `x`. -/
theorem IsEvenlyCovered.eventually {I : Type*} [TopologicalSpace I] {f : M → X} {x : X}
    (h : IsEvenlyCovered f x I) : ∀ᶠ y in 𝓝 x, IsEvenlyCovered f y I := by
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := h
  exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => ⟨hI, U, hy, hU, hfU, H, hH⟩

/-- The identity map evenly covers every point, the fibre being a single point. -/
theorem isEvenlyCovered_id (x : X) : IsEvenlyCovered (id : X → X) x ((id : X → X) ⁻¹' {x}) := by
  have : Unique ((id : X → X) ⁻¹' {x}) := ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext y.2⟩
  exact ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
    (Homeomorph.prodUnique (Set.univ : Set X) ((id : X → X) ⁻¹' {x})).symm, fun _ => rfl⟩

/-- Adjoining to the covering space further points, whose images are not evenly covered, does not
change which points are evenly covered. -/
theorem IsEvenlyCovered.sumElim {E' I : Type*} [TopologicalSpace E'] [TopologicalSpace I]
    {f : M → X} {g : E' → X} {x : X} (h : IsEvenlyCovered f x I)
    (hg : ∀ y, ¬ IsEvenlyCovered f (g y) I) : IsEvenlyCovered (Sum.elim f g) x I := by
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := h
  have hgU : ∀ y, g y ∉ U := fun y hy => hg y ⟨hI, U, hy, hU, hfU, H, hH⟩
  have hEq : Sum.elim f g ⁻¹' U = Sum.inl '' (f ⁻¹' U) := by
    ext z
    rcases z with q | y
    · simp
    · simp [hgU y]
  let e := (Topology.IsOpenEmbedding.inl (X := M) (Y := E')).isEmbedding.homeomorphImage (f ⁻¹' U)
  refine ⟨hI, U, hxU, hU, ?_, (Homeomorph.setCongr hEq).trans (e.symm.trans H), ?_⟩
  · rw [hEq]
    exact Topology.IsOpenEmbedding.inl.isOpenMap _ hfU
  · rintro ⟨z, hz⟩
    have hz' : z ∈ Sum.inl '' (f ⁻¹' U) := hEq ▸ hz
    obtain ⟨q, hq, rfl⟩ := hz'
    have h1 : e.symm ⟨Sum.inl q, ⟨q, hq, rfl⟩⟩ = ⟨q, hq⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    show (H (e.symm ⟨Sum.inl q, _⟩)).1.1 = f q
    rw [h1, hH]

/-- Composing with an open embedding of the base keeps a point evenly covered. -/
theorem IsEvenlyCovered.isOpenEmbedding_comp {X' I : Type*} [TopologicalSpace X']
    [TopologicalSpace I] {f : M → X} {x : X} (h : IsEvenlyCovered f x I) {j : X → X'}
    (hj : IsOpenEmbedding j) : IsEvenlyCovered (j ∘ f) (j x) I := by
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := h
  have hEq : j ∘ f ⁻¹' (j '' U) = f ⁻¹' U := by
    rw [preimage_comp, hj.injective.preimage_image]
  refine ⟨hI, j '' U, ⟨x, hxU, rfl⟩, hj.isOpenMap _ hU, by rwa [hEq],
    (Homeomorph.setCongr hEq).trans
      (H.trans ((hj.isEmbedding.homeomorphImage U).prodCongr (Homeomorph.refl I))), ?_⟩
  intro y
  exact congrArg j (hH ⟨y.1, hEq ▸ y.2⟩)

section Involution

variable {p : M → X} {τ : M → M}

omit [TopologicalSpace M] [TopologicalSpace X] in
/-- The saturation of a set under a map whose fibres are the orbits of an involution `τ`. -/
theorem preimage_image_of_involution (hττ : ∀ x, τ (τ x) = x)
    (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x) (W : Set M) :
    p ⁻¹' (p '' W) = W ∪ τ ⁻¹' W := by
  ext y
  constructor
  · rintro ⟨w, hw, hwy⟩
    rcases (hfib w y).1 hwy with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr (by simpa [hττ] using hw)
  · rintro (hy | hy)
    · exact ⟨y, hy, rfl⟩
    · exact ⟨τ y, hy, ((hfib y (τ y)).2 (Or.inr rfl)).symm⟩

/-- A quotient map whose fibres are the orbits of a continuous involution is an open map. -/
theorem isOpenMap_of_involution (hp : IsQuotientMap p) (hτ : Continuous τ)
    (hττ : ∀ x, τ (τ x) = x) (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x) : IsOpenMap p := by
  intro W hW
  rw [← hp.isOpen_preimage, preimage_image_of_involution hττ hfib]
  exact hW.union (hW.preimage hτ)

/-- Let `p` be a quotient map on a Hausdorff space whose fibres are the orbits `{x, τ x}` of a
continuous involution `τ`.  If `τ` moves `x`, then `p x` is evenly covered by `p` with two
sheets. -/
theorem isEvenlyCovered_fin_two_of_involution [T2Space M] (hp : IsQuotientMap p)
    (hτ : Continuous τ) (hττ : ∀ x, τ (τ x) = x)
    (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x) {x : M} (hx : τ x ≠ x) :
    IsEvenlyCovered p (p x) (Fin 2) := by
  have hopen : IsOpenMap p := isOpenMap_of_involution hp hτ hττ hfib
  have hτp : ∀ y, p (τ y) = p y := fun y => ((hfib y (τ y)).2 (Or.inr rfl)).symm
  obtain ⟨A, A', hA, hA', hxA, hxA', hdisj⟩ := t2_separation hx.symm
  set W : Set M := A ∩ τ ⁻¹' A' with hW
  have hWo : IsOpen W := hA.inter (hA'.preimage hτ)
  have hxW : x ∈ W := ⟨hxA, hxA'⟩
  have hWτ : ∀ y ∈ W, τ y ∉ W := fun y hy hy' =>
    Set.disjoint_left.1 hdisj hy'.1 hy.2
  have hinj : W.InjOn p := by
    intro y hy y' hy' h
    rcases (hfib y y').1 h with rfl | rfl
    · rfl
    · exact absurd hy' (hWτ y hy)
  have : Nonempty (X → M) := ⟨fun _ => x⟩
  let U : Fin 2 → Set M := fun i => if i = 0 then W else τ ⁻¹' W
  have hU0 : U 0 = W := rfl
  have hU1 : U 1 = τ ⁻¹' W := rfl
  have hUo : ∀ i, IsOpen (U i) := by
    intro i
    fin_cases i
    · exact hWo
    · exact hWo.preimage hτ
  have hUsurj : ∀ i, (U i).SurjOn p (p '' W) := by
    intro i
    fin_cases i
    · exact Set.surjOn_image p W
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨τ w, by simpa [hU1, hττ] using hw, hτp w⟩
  have hUinj : ∀ i, (U i).InjOn p := by
    intro i
    fin_cases i
    · exact hinj
    · intro y hy y' hy' h
      have h1 : τ y = τ y' := hinj hy hy' (by rw [hτp, hτp, h])
      simpa [hττ] using congrArg τ h1
  let ht := (hopen W hWo).trivializationDiscrete (f := p) U (p '' W)
    (fun i S hS => ⟨fun h => (h.preimage hp.continuous).inter (hUo i), fun h => by
      have : S = p '' (p ⁻¹' S ∩ U i) := by
        apply Set.Subset.antisymm
        · intro s hs
          obtain ⟨u, hu, rfl⟩ := hUsurj i (hS hs)
          exact ⟨u, ⟨hs, hu⟩, rfl⟩
        · rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
          exact hu
      rw [this]
      exact hopen _ h⟩)
    hUinj hUsurj
    (by
      intro i j hij
      have key : Disjoint W (τ ⁻¹' W) := Set.disjoint_left.2 fun y hy hy' => hWτ y hy hy'
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact key
      · exact key.symm
      · exact absurd rfl hij)
    (by
      rw [preimage_image_of_involution hττ hfib]
      rintro y (hy | hy)
      · exact Set.mem_iUnion.2 ⟨0, hy⟩
      · exact Set.mem_iUnion.2 ⟨1, hy⟩)
  have hb : ht.baseSet = p '' W := IsOpen.trivializationDiscrete_baseSet ..
  exact IsEvenlyCovered.of_trivialization (t := ht) (hb ▸ ⟨x, hxW, rfl⟩)

end Involution

noncomputable section

namespace BranchedCover

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

open Classical in
/-- A partial homeomorphism `e` of `X`, cut down to an open set `W` contained in the subset `S`,
as a partial homeomorphism of the subspace `S`: its domain consists of the points of `S` that lie
in `W` and in the domain of `e`, and there it is `e`.  The point `x₀` of `S` is the value of the
inverse off its domain. -/
def chartOnSubtype (e : OpenPartialHomeomorph X Z) {S W : Set X} (hW : IsOpen W) (hWS : W ⊆ S)
    (x₀ : S) : OpenPartialHomeomorph S Z where
  toFun x := e x
  invFun z := if h : e.symm z ∈ S then ⟨e.symm z, h⟩ else x₀
  source := Subtype.val ⁻¹' (e.source ∩ W)
  target := e.target ∩ e.symm ⁻¹' W
  map_source' x hx := ⟨e.map_source hx.1, by
    rw [mem_preimage, e.left_inv hx.1]
    exact hx.2⟩
  map_target' z hz := by
    rw [dif_pos (hWS hz.2)]
    exact ⟨e.map_target hz.1, hz.2⟩
  left_inv' x hx := by
    have h : e.symm (e x) = x := e.left_inv hx.1
    simp only [h, Subtype.coe_prop, dite_true]
  right_inv' z hz := by
    rw [dif_pos (hWS hz.2)]
    exact e.right_inv hz.1
  open_source := (e.open_source.inter hW).preimage continuous_subtype_val
  open_target := e.isOpen_inter_preimage_symm hW
  continuousOn_toFun := e.continuousOn.comp continuous_subtype_val.continuousOn
    fun x hx => hx.1
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (e.continuousOn_symm.mono inter_subset_left).congr fun z hz => ?_
    simp only [Function.comp_apply]
    rw [dif_pos (hWS hz.2)]

/-- The value of `chartOnSubtype` at a point. -/
theorem chartOnSubtype_apply (e : OpenPartialHomeomorph X Z) {S W : Set X} (hW : IsOpen W)
    (hWS : W ⊆ S) (x₀ : S) (x : S) : chartOnSubtype e hW hWS x₀ x = e x := rfl

/-- The domain of `chartOnSubtype`. -/
theorem chartOnSubtype_source (e : OpenPartialHomeomorph X Z) {S W : Set X} (hW : IsOpen W)
    (hWS : W ⊆ S) (x₀ : S) :
    (chartOnSubtype e hW hWS x₀).source = Subtype.val ⁻¹' (e.source ∩ W) := rfl

/-- The image of `chartOnSubtype`. -/
theorem chartOnSubtype_target (e : OpenPartialHomeomorph X Z) {S W : Set X} (hW : IsOpen W)
    (hWS : W ⊆ S) (x₀ : S) :
    (chartOnSubtype e hW hWS x₀).target = e.target ∩ e.symm ⁻¹' W := rfl

open Classical in
/-- A partial homeomorphism of an open subspace `U` of `X`, as a partial homeomorphism of `X`:
its domain is the image in `X` of the domain of `e`, and there it is `e`.  The point `z₀` is its
value off `U`. -/
def chartOfSubtype {U : Set X} (e : OpenPartialHomeomorph U Z) (hU : IsOpen U) (z₀ : Z) :
    OpenPartialHomeomorph X Z where
  toFun x := if h : x ∈ U then e ⟨x, h⟩ else z₀
  invFun z := e.symm z
  source := Subtype.val '' e.source
  target := e.target
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Subtype.coe_prop, dite_true]
    exact e.map_source hx
  map_target' z hz := ⟨e.symm z, e.map_target hz, rfl⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Subtype.coe_prop, dite_true, Subtype.coe_eta]
    rw [e.left_inv hx]
  right_inv' z hz := by
    simp only [Subtype.coe_prop, dite_true, Subtype.coe_eta]
    exact e.right_inv hz
  open_source := hU.isOpenMap_subtype_val _ e.open_source
  open_target := e.open_target
  continuousOn_toFun := by
    have hfun : (fun x : X => if h : x ∈ U then e ⟨x, h⟩ else z₀) ∘ Subtype.val = e := by
      funext x
      simp only [Function.comp_apply, Subtype.coe_prop, dite_true, Subtype.coe_eta]
    rintro _ ⟨x, hx, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hU.isOpenEmbedding_subtypeVal.continuousAt_iff, hfun]
    exact e.continuousAt hx
  continuousOn_invFun := continuous_subtype_val.comp_continuousOn e.continuousOn_symm

/-- The value of `chartOfSubtype` at a point of `U`. -/
theorem chartOfSubtype_apply_coe {U : Set X} (e : OpenPartialHomeomorph U Z) (hU : IsOpen U)
    (z₀ : Z) (x : U) : chartOfSubtype e hU z₀ x = e x := by
  exact dif_pos x.2

/-- The domain of `chartOfSubtype`. -/
theorem chartOfSubtype_source {U : Set X} (e : OpenPartialHomeomorph U Z) (hU : IsOpen U)
    (z₀ : Z) : (chartOfSubtype e hU z₀).source = Subtype.val '' e.source := rfl

/-- The image of `chartOfSubtype`. -/
theorem chartOfSubtype_target {U : Set X} (e : OpenPartialHomeomorph U Z) (hU : IsOpen U)
    (z₀ : Z) : (chartOfSubtype e hU z₀).target = e.target := rfl

end BranchedCover

end
