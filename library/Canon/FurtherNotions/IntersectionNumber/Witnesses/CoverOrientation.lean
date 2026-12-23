/-
Orientations of the two spaces of a covering.
-/
import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.TopManifold.OrientationPreserving.Sanity
import Canon.Topology.Covering.Deck

/-!
# Orientations of the two spaces of a covering

Let `p : E → X` be a local homeomorphism of manifolds that carries an orientation of `E` to one of
`X` near every point, for instance a covering.  Then the covering transformations preserve the
orientation of `E`.  Conversely, an orientation of `E` that they preserve comes from one of `X`, if
`p` is a regular covering.  Every orientation of `X` comes from one of `E`.

## Main results

* `FurtherNotions.Wall.preservesOn_deck`: covering transformations preserve the orientation.
* `FurtherNotions.Wall.exists_orientation_base`: the orientation of `X`.
* `FurtherNotions.Wall.exists_orientation_cover`: the orientation of `E`.
* `FurtherNotions.Wall.exists_orientation_of_connected`: all orientations of a connected cover.
-/

open FiniteTypeFoundations.LocalDegree Set TopManifold Topology

noncomputable section

namespace FurtherNotions.Wall

variable {n : ℕ} {T E X : Type} [TopologicalSpace T] [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X}

/-- Two orientations of a space with connected interior are equal or opposite. -/
theorem orientation_eq_or_eq_neg [T2Space E] [ConnectedSpace ↥(manifoldInterior n E)]
    (o o' : Orientation n E) : o = o' ∨ ∀ x, (o'.toFun x).val = -(o.toFun x).val := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(manifoldInterior n E))
  obtain ⟨e, he⟩ := exists_chart_of_orientation o x₀
  rcases localOrientation_int_eq_or_eq_neg e he (o.toFun x₀) (o'.toFun x₀) with h | h
  · exact Or.inl (orientation_eq_of_val_eq o o' h.symm)
  · obtain ⟨o₁, ho₁⟩ := exists_orientation_neg o
    obtain rfl := orientation_eq_of_val_eq o' o₁ (h.trans (ho₁ x₀).symm)
    exact Or.inr ho₁

/-- A homeomorphism carries every orientation to one that it preserves. -/
theorem exists_orientation_preservesOn_homeomorph [T2Space E] (f : E ≃ₜ X)
    (o : Orientation n E) : ∃ o' : Orientation n X, o.PreservesOn o' f univ := by
  have : T2Space X := f.symm.isEmbedding.t2Space
  obtain ⟨o', ho'⟩ := exists_orientation_preservesOn f.symm.isOpenEmbedding o
  obtain ⟨o₁, ho₁⟩ := exists_orientation_preservesOn f.isOpenEmbedding o'
  have hid : o₁.PreservesOn o id univ :=
    PreservesOn.congr (PreservesOn.comp ho₁ ho' isOpen_univ (mapsTo_univ _ _))
      fun x _ => f.symm_apply_apply x
  obtain rfl := preservesOn_id_univ_iff.1 hid
  exact ⟨o', ho₁⟩

/-- Near a point a local homeomorphism is an open embedding. -/
theorem exists_isOpenEmbedding (hp : IsLocalHomeomorph p) (e : E) :
    ∃ V, IsOpen V ∧ e ∈ V ∧ IsOpenEmbedding (V.domRestrict p) := by
  obtain ⟨φ, he, rfl⟩ := hp e
  exact ⟨φ.source, φ.open_source, he, φ.isOpenEmbedding_restrict⟩

/-- A local homeomorphism to a manifold comes from a manifold. -/
theorem isTopologicalManifold_of_isLocalHomeomorph [SecondCountableTopology E] [T2Space E]
    [NeZero n] (hX : IsTopologicalManifold n X) (hp : IsLocalHomeomorph p) :
    IsTopologicalManifold n E :=
  isTopologicalManifold_of_forall_exists_chart fun e => by
    obtain ⟨φ, he, rfl⟩ := hp e
    obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart (φ e)
    exact ⟨φ.trans Φ, he, hΦ⟩

/-- A local homeomorphism carries only one class to a given one. -/
theorem source_unique [T1Space E] [T1Space X] (hp : IsLocalHomeomorph p) {μ ν : ClassFamily n E}
    {κ : ClassFamily n X} {e : E} (h : Carries μ κ p e) (h' : Carries ν κ p e) : μ e = ν e := by
  obtain ⟨V, hV, he, hpV⟩ := exists_isOpenEmbedding hp e
  have : Nonempty V := ⟨⟨e, he⟩⟩
  let s : X → E := fun x => (hpV.toOpenPartialHomeomorph _).symm x
  have hs : ∀ a ∈ V, s (p a) = a := fun a ha =>
    congrArg Subtype.val (hpV.toOpenPartialHomeomorph_left_inv (x := ⟨a, ha⟩))
  have key : ∀ {μ : ClassFamily n E}, Carries μ κ p e → Carries κ μ s (p e) := fun {μ} h =>
    h.of_comp hV he hpV ((Carries.self μ e).congr (Filter.eventuallyEq_of_mem (hV.mem_nhds he)
      fun a ha => (hs a ha).symm))
  have h1 := (key h).unique (key h')
  rwa [hs e he] at h1

/-- If a map followed by the local homeomorphism `p` carries a class, then so does the map. -/
theorem carries_of_comp [T1Space T] [T1Space E] [T1Space X] (hp : IsLocalHomeomorph p) {f : T → E}
    {μ : ClassFamily n T} {ν : ClassFamily n E} {κ : ClassFamily n X} {U : Set T} (hU : IsOpen U)
    {x : T} (hx : x ∈ U) (hf : IsOpenEmbedding (U.domRestrict f)) (h : Carries μ κ (p ∘ f) x)
    (h' : Carries ν κ p (f x)) : Carries μ ν f x := by
  obtain ⟨ν', hν'⟩ := exists_carries hU hf μ
  exact (hν' x hx).congr_target (source_unique hp ((hν' x hx).of_comp hU hx hf h) h')

variable [NeZero n] (hE : IsTopologicalManifold n E) (hX : IsTopologicalManifold n X)
  (hp : IsLocalHomeomorph p) {o : Orientation n E} {o' : Orientation n X}

include hE hX hp

/-- Near every point `p` preserves the orientations if it carries the one to the other at every
interior point. -/
theorem forall_preservesOn_iff : (∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) ↔
    ∀ e ∈ manifoldInterior n E, Carries (localClass o) (localClass o') p e := by
  have := hE.t2Space
  constructor
  · intro h e he
    obtain ⟨U, hU, hoU⟩ := h e
    obtain ⟨V, hV, heV, hpV⟩ := exists_isOpenEmbedding hp e
    have hW : IsOpen (interior U ∩ V) := isOpen_interior.inter hV
    have hpW : IsOpenEmbedding ((interior U ∩ V).domRestrict p) :=
      hpV.comp (IsOpenEmbedding.of_comp (inclusion inter_subset_right)
        hV.isOpenEmbedding_subtypeVal hW.isOpenEmbedding_subtypeVal)
    exact (preservesOn_iff hE hX hW hpW).1
      (PreservesOn.mono hoU (inter_subset_left.trans interior_subset)) e
      ⟨mem_interior_iff_mem_nhds.2 hU, heV⟩ he
  · intro h e
    obtain ⟨V, hV, heV, hpV⟩ := exists_isOpenEmbedding hp e
    exact ⟨V, hV.mem_nhds heV, (preservesOn_iff hE hX hV hpV).2 fun x _ hx => h x hx⟩

/-- **Lifts.**  An open embedding in `E` preserves the orientation of `E` if its composite with `p`
preserves that of `X`. -/
theorem preservesOn_of_comp (h : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) {s : T → E}
    (hs : IsOpenEmbedding s) {oT : Orientation n T}
    (hT : ∀ x, ∃ U ∈ 𝓝 x, oT.PreservesOn o' (p ∘ s) U) : oT.PreservesOn o s univ := by
  have := hE.t2Space
  have := hX.t2Space
  have hT' := hE.of_isOpenEmbedding hs
  have := hT'.t2Space
  have hsu : IsOpenEmbedding (univ.domRestrict s) :=
    hs.comp isOpen_univ.isOpenEmbedding_subtypeVal
  refine (preservesOn_iff hT' hE isOpen_univ hsu).2 fun x _ hx => ?_
  exact carries_of_comp hp isOpen_univ (mem_univ x) hsu
    ((forall_preservesOn_iff hT' hX (hp.comp hs.isLocalHomeomorph)).1 hT x hx)
    ((forall_preservesOn_iff hE hX hp).1 h (s x)
      ((mem_manifoldInterior_iff_of_isOpenEmbedding hs x).2 hx))

/-- **Covering transformations preserve the orientation.** -/
theorem preservesOn_deck (h : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) (τ : deckTransformations p) :
    o.PreservesOn o τ.1 univ :=
  preservesOn_of_comp hE hX hp h τ.1.isOpenEmbedding (by
    rw [show p ∘ τ.1 = p from τ.2]
    exact h)

omit hp in
/-- **The orientation of the base.**  An orientation of the space of a regular covering that the
covering transformations preserve comes from one of the base. -/
theorem exists_orientation_base (hp : IsNormalCovering p) (hs : Function.Surjective p)
    (h : ∀ τ : deckTransformations p, o.PreservesOn o τ.1 univ) :
    ∃ o' : Orientation n X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U := by
  have := hE.t2Space
  have := hX.t2Space
  have := regularSpace_of_manifold hE
  have hl := hp.isCoveringMap.isLocalHomeomorph
  choose s hs using hs
  choose V hV heV hpV using exists_isOpenEmbedding hl
  choose ν hν using fun e => exists_carries (hV e) (hpV e) (localClass o)
  have key : ∀ e ∈ manifoldInterior n E, Carries (localClass o) (fun x => ν (s x) x) p e := by
    intro e he
    obtain ⟨τ, hτ, hτe⟩ := hp.exists_deck e (s (p e)) (hs _).symm
    have h1 := (preservesOn_iff hE hE isOpen_univ
      (τ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).1 (h ⟨τ, hτ⟩) e trivial he
    have h2 := h1.comp (hν (s (p e)) (τ e) (hτe ▸ heV _))
    rw [show p ∘ τ = p from hτ] at h2
    exact h2.congr_target rfl
  have hfam : IsFamilyOn (fun x => ν (s x) x) (manifoldInterior n X) := by
    refine IsFamilyOn.of_local fun x hx => ?_
    let W := V (s x) ∩ manifoldInterior n E
    have hW : IsOpen W := (hV _).inter (isOpen_manifoldInterior hE)
    have hpW : IsOpenEmbedding (W.domRestrict p) :=
      (hpV (s x)).comp (IsOpenEmbedding.of_comp (inclusion inter_subset_left)
        (hV _).isOpenEmbedding_subtypeVal hW.isOpenEmbedding_subtypeVal)
    refine ⟨p '' W, ⟨s x, ⟨heV _, ?_⟩, hs x⟩, ?_, ((isFamilyOn_localClass o hE).mono hW
      inter_subset_right).image hpW fun e he => key e he.2⟩
    · exact (mem_manifoldInterior_iff_of_embedding (hV _) (hpV _) (heV _)).1 ((hs x).symm ▸ hx)
    · rintro _ ⟨e, he, rfl⟩
      exact (mem_manifoldInterior_iff_of_embedding (hV _) (hpV _) he.1).2 he.2
  obtain ⟨o', ho'⟩ := exists_orientation hX hfam
  refine ⟨o', (forall_preservesOn_iff hE hX hl).2 fun e he => (key e he).congr_target ?_⟩
  exact (ho' _ ((mem_manifoldInterior_iff_of_embedding (hV _) (hpV _) (heV _)).2 he)).symm

omit o in
/-- **The orientation of the cover.**  Every orientation of the base comes from one of the cover. -/
theorem exists_orientation_cover (o' : Orientation n X) :
    ∃ o : Orientation n E, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U := by
  have := hE.t2Space
  have := hX.t2Space
  have := regularSpace_of_manifold hX
  have hI : ∀ {e}, e ∈ manifoldInterior n E ↔ p e ∈ manifoldInterior n X := fun {e} =>
    have ⟨V, hV, heV, hpV⟩ := exists_isOpenEmbedding hp e
    (mem_manifoldInterior_iff_of_embedding hV hpV heV).symm
  choose φ heφ hφ using id hp
  have hs : ∀ e, ∀ x ∈ (φ e).target, p ((φ e).symm x) = x := fun e x hx =>
    (congrFun (hφ e) _).trans ((φ e).right_inv hx)
  choose ν hν using fun e =>
    exists_carries (φ e).open_target (φ e).symm.isOpenEmbedding_restrict (localClass o')
  have hν' : ∀ e, ∀ a ∈ (φ e).source, Carries (ν e) (localClass o') p a := fun e a ha => by
    have hpa := (φ e).map_source ha
    have h := (hν e _ hpa).of_comp (φ e).open_target hpa (φ e).symm.isOpenEmbedding_restrict
      ((Carries.self (localClass o') _).congr (Filter.eventuallyEq_of_mem
        ((φ e).open_target.mem_nhds hpa) fun x hx => (hs e x hx).symm))
    rwa [(φ e).left_inv ha] at h
  have heq : ∀ e, ∀ a ∈ (φ e).source, ν e a = ν a a := fun e a ha =>
    source_unique hp (hν' e a ha) (hν' a a (heφ a))
  have hfam : IsFamilyOn (fun e => ν e e) (manifoldInterior n E) := by
    refine IsFamilyOn.of_local fun e he => ?_
    let W := (φ e).target ∩ manifoldInterior n X
    have hW : IsOpen W := (φ e).open_target.inter (isOpen_manifoldInterior hX)
    have hsW : IsOpenEmbedding (W.domRestrict (φ e).symm) :=
      (φ e).symm.isOpenEmbedding_restrict.comp
        (IsOpenEmbedding.of_comp (inclusion inter_subset_left)
          (φ e).open_target.isOpenEmbedding_subtypeVal hW.isOpenEmbedding_subtypeVal)
    refine ⟨(φ e).symm '' W, ⟨φ e e, ⟨(φ e).map_source (heφ e), ?_⟩, (φ e).left_inv (heφ e)⟩, ?_,
      ((isFamilyOn_localClass o' hX).mono hW inter_subset_right).image hsW fun x hx =>
        (hν e x hx.1).congr_target (heq e _ ((φ e).map_target hx.1))⟩
    · exact congrFun (hφ e) e ▸ hI.1 he
    · rintro _ ⟨x, hx, rfl⟩
      exact hI.2 ((hs e x hx.1).symm ▸ hx.2)
  obtain ⟨o, ho⟩ := exists_orientation hE hfam
  refine ⟨o, (forall_preservesOn_iff hE hX hp).2 fun e he => ?_⟩
  obtain ⟨U, hU, q, rfl, hc, hi, α, hα, hpα⟩ := hν' e e (heφ e)
  exact ⟨U, hU, q, rfl, hc, hi, α, hα.trans (ho _ he).symm, hpα⟩

/-- **Connected covers.**  If the interior of `E` is connected and `X` has an orientation, then
every orientation of `E` comes from one of `X`. -/
theorem exists_orientation_of_connected [ConnectedSpace ↥(manifoldInterior n E)]
    (o : Orientation n E) (o' : Orientation n X) :
    ∃ o' : Orientation n X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U := by
  have := hE.t2Space
  obtain ⟨o₁, h⟩ := exists_orientation_cover hE hX hp o'
  rcases orientation_eq_or_eq_neg o₁ o with rfl | ho
  · exact ⟨o', h⟩
  · obtain ⟨o'₁, ho'⟩ := exists_orientation_neg o'
    exact ⟨o'₁, fun e => (h e).imp fun U hU => ⟨hU.1, PreservesOn.neg hU.2 ho ho'⟩⟩

end FurtherNotions.Wall
