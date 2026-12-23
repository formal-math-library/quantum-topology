/-
The orientation descended along a local homeomorphism.
-/
import Canon.Lemmas.Duality.OrientationGluing
import Canon.Lemmas.Duality.Oriented.OpenEmbedding

/-!
# Descent of orientations

Let `p : E → M` be a surjective local homeomorphism and let `O` be an orientation of `E` which is
kept by maps over `M` joining any two points of a fibre, for instance the translations of the
orbit map of a free action.  The images of `O` on the open sets on which `p` is injective are the
orientation of `M` whose pull-back along `p` is `O`.

## Main definitions and results

* `AlgebraicTopology.descentOrientation p O`: the descended orientation.
* `AlgebraicTopology.isOrientation_descentOrientation`,
  `AlgebraicTopology.pullbackOrientation_descentOrientation`.
* `AlgebraicTopology.mapsOrientation_descentOrientation`: maps under `p`.
* `AlgebraicTopology.MapsOrientation.reflect`: orientations are reflected by open embeddings.
-/

open Set Topology Function

noncomputable section

namespace AlgebraicTopology

variable {E M : Type} [TopologicalSpace E] [TopologicalSpace M] {n : ℕ}
  {O : singularChain E n → E → Prop}

/-- An orientation is determined by any relation between orientations. -/
theorem IsOrientation.eq_of_forall_imp {O' : singularChain E n → E → Prop} (hO : IsOrientation O)
    (hO' : IsOrientation O') (h : ∀ z x, O z x → O' z x) : O = O' := by
  refine funext fun z => funext fun x => propext ⟨h z x, fun hz => ?_⟩
  obtain ⟨_, hN, w, -, hw⟩ := hO.exists_nhds x
  have hwx := hw x (mem_of_mem_nhds hN)
  exact hO.of_homologousRel hwx (hO'.homologousRel (h w x hwx) hz)

/-- An open embedding which carries an orientation to another reflects it. -/
theorem MapsOrientation.reflect [T1Space M] {O' : singularChain M n → M → Prop} {g : C(E, M)}
    (h : MapsOrientation g O O') (hg : IsOpenEmbedding g) (hO : IsOrientation O)
    (hO' : IsOrientation O') {z : singularChain E n} {x : E}
    (hz : O' (singularChainPush n g z) (g x)) : O z x := by
  obtain ⟨_, hN, w, -, hw⟩ := hO.exists_nhds x
  have hwx := hw x (mem_of_mem_nhds hN)
  refine hO.of_homologousRel hwx (HomologousRel.of_sub
    (homologousRel_compl_of_singularChainPush hg ?_ ?_))
  · rw [image_singleton]
    exact isClosed_singleton
  · rw [image_singleton, map_sub]
    exact (hO'.homologousRel (h w x hwx) hz).sub_zero

/-- The sections of a map over the open sets on which it is injective. -/
def sectionMap (p : C(E, M)) (V : {V : Set E // IsOpen V ∧ InjOn p V}) : C(V.1, M) :=
  p.comp (subsetInclusion V.1)

/-- The descended orientation: the images of `O` on the open sets on which `p` is injective. -/
def descentOrientation (p : C(E, M)) (O : singularChain E n → E → Prop) :
    singularChain M n → M → Prop :=
  gluedOrientation (sectionMap p) fun V => pullbackOrientation (subsetInclusion V.1) O

variable {p : C(E, M)}

/-- A section is openly embedded. -/
theorem isOpenEmbedding_sectionMap (hp : IsLocalHomeomorph p)
    (V : {V : Set E // IsOpen V ∧ InjOn p V}) : IsOpenEmbedding (sectionMap p V) :=
  (hp.comp V.2.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
    (injOn_iff_injective.1 V.2.2)

/-- The images on the sections agree. -/
theorem orientationsAgree_sectionMap [T1Space E] (hp : IsLocalHomeomorph p)
    (hO : IsOrientation O)
    (hdeck : ∀ a b, p a = p b → ∃ f : C(E, E), Injective f ∧ f a = b ∧ (∀ x, p (f x) = p x) ∧
      MapsOrientation f O O) :
    OrientationsAgree (sectionMap p) fun V => pullbackOrientation (subsetInclusion V.1) O := by
  intro i j a b z z' hab hz hz'
  obtain ⟨f, hf, hfa, hpf, hfO⟩ := hdeck a b hab
  let U : Set E := i.1 ∩ f ⁻¹' j.1
  have hU : IsOpen U := i.2.1.inter (j.2.1.preimage f.continuous)
  let α : C(U, i.1) := ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let β : C(U, j.1) :=
    ⟨fun x => ⟨f x.1, x.2.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hc : ∀ {S : Set E}, IsOpen S → IsOrientation (pullbackOrientation (subsetInclusion S) O) :=
    fun hS => hO.pullback hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hβinj : Injective β := fun x y e => Subtype.ext (hf (congrArg Subtype.val e))
  have hflh : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp (g := p)
    (by rw [show p ∘ f = p from funext hpf]; exact hp) hp f.continuous
  have hβo : IsOpenMap β := fun S hS => by
    refine isOpen_induced_iff.2 ⟨_, (hflh.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      |>.isOpenMap S hS, ?_⟩
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, Subtype.ext e⟩,
      fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg Subtype.val e⟩⟩
  have hαo : IsOpenMap α := fun S hS => by
    refine isOpen_induced_iff.2 ⟨_, hU.isOpenMap_subtype_val S hS, ?_⟩
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, Subtype.ext e⟩,
      fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg Subtype.val e⟩⟩
  have hαO : MapsOrientation α (pullbackOrientation (subsetInclusion U) O)
      (pullbackOrientation (subsetInclusion i.1) O) :=
    mapsOrientation_pullbackOrientation_of_comp_eq (g := α)
      (fun x y e => Subtype.ext (congrArg (fun w : i.1 => (w : E)) e)) hαo
      (p := subsetInclusion U) (p' := subsetInclusion i.1) fun _ => rfl
  have hβO : MapsOrientation β (pullbackOrientation (subsetInclusion U) O)
      (pullbackOrientation (subsetInclusion j.1) O) := by
    refine mapsOrientation_pullbackOrientation_of_forall hβinj hβo
      (fun x y e => hf e) fun w y hw => ?_
    have e : (subsetInclusion j.1).comp β = f.comp (subsetInclusion U) := rfl
    rw [← singularChainPush_comp, e, singularChainPush_comp]
    exact hfO _ _ hw
  have hau : (a : E) ∈ U := ⟨a.2, show f a ∈ j.1 by rw [hfa]; exact b.2⟩
  obtain rfl : β ⟨a, hau⟩ = b := Subtype.ext hfa
  exact homologousRel_push_of_agree (hc i.2.1) (hc j.2.1) (hc hU) hαO hβO
    (isOpenEmbedding_sectionMap hp i).injective (isOpenEmbedding_sectionMap hp j).injective
    (fun x => (hpf x.1).symm) ⟨a, hau⟩ hz hz'

variable [T1Space E]

/-- **The descended orientation is an orientation.** -/
theorem isOrientation_descentOrientation (hp : IsLocalHomeomorph p) (hsurj : Surjective p)
    (hO : IsOrientation O)
    (hdeck : ∀ a b, p a = p b → ∃ f : C(E, E), Injective f ∧ f a = b ∧ (∀ x, p (f x) = p x) ∧
      MapsOrientation f O O) :
    IsOrientation (descentOrientation p O) := by
  refine isOrientation_gluedOrientation (isOpenEmbedding_sectionMap hp) (fun y => ?_)
    (fun V => hO.pullback V.2.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    (orientationsAgree_sectionMap hp hO hdeck)
  obtain ⟨a, rfl⟩ := hsurj y
  obtain ⟨φ, ha, hφ⟩ := hp a
  exact ⟨⟨φ.source, φ.open_source, hφ ▸ φ.injOn⟩, ⟨a, ha⟩, rfl⟩

/-- **The pull-back of the descended orientation is the orientation.** -/
theorem pullbackOrientation_descentOrientation [T1Space M] (hp : IsLocalHomeomorph p)
    (hsurj : Surjective p) (hO : IsOrientation O)
    (hdeck : ∀ a b, p a = p b → ∃ f : C(E, E), Injective f ∧ f a = b ∧ (∀ x, p (f x) = p x) ∧
      MapsOrientation f O O) :
    pullbackOrientation p (descentOrientation p O) = O := by
  refine (hO.eq_of_forall_imp
    ((isOrientation_descentOrientation hp hsurj hO hdeck).pullback hp) fun z a hz => ?_).symm
  obtain ⟨φ, ha, hφ⟩ := hp a
  let V : {V : Set E // IsOpen V ∧ InjOn p V} := ⟨φ.source, φ.open_source, hφ ▸ φ.injOn⟩
  obtain ⟨_, hN, w, -, hw⟩ :=
    (hO.pullback (p := subsetInclusion V.1)
      V.2.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph).exists_nhds (⟨a, ha⟩ : V.1)
  have hwa := hw _ (mem_of_mem_nhds hN)
  refine ⟨V.1, V.2.1, ha, V.2.2, singularChainPush n (subsetInclusion V.1) w, ⟨w, rfl⟩,
    hO.homologousRel hz
      (mapsOrientation_pullbackOrientation_self (ι := subsetInclusion V.1) hO
        Subtype.val_injective w ⟨a, ha⟩ hwa), ?_⟩
  rw [← singularChainPush_comp]
  exact mapsOrientation_gluedOrientation (f := sectionMap p) V w ⟨a, ha⟩ hwa

/-- **Maps under `p`.**  A map of `M` under which lies an open map of `E` keeping the orientation
keeps the descended one. -/
theorem mapsOrientation_descentOrientation (hp : IsLocalHomeomorph p) (hsurj : Surjective p)
    (hO : IsOrientation O)
    (hdeck : ∀ a b, p a = p b → ∃ f : C(E, E), Injective f ∧ f a = b ∧ (∀ x, p (f x) = p x) ∧
      MapsOrientation f O O)
    {g : C(M, M)} (hg : Injective g) {f : C(E, E)} (hf : Injective f) (hfo : IsOpenMap f)
    (hcomm : ∀ x, p (f x) = g (p x)) (hfO : MapsOrientation f O O) :
    MapsOrientation g (descentOrientation p O) (descentOrientation p O) := by
  refine mapsOrientation_gluedOrientation_of_forall hg
    (isOrientation_descentOrientation hp hsurj hO hdeck) fun i => ?_
  let j : {V : Set E // IsOpen V ∧ InjOn p V} := ⟨f '' i.1, hfo _ i.2.1, by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hcomm, hcomm] at e
    rw [i.2.2 ha hb (hg e)]⟩
  let β : C(i.1, j.1) := ⟨fun x => ⟨f x.1, mem_image_of_mem f x.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hβinj : Injective β := fun x y e => Subtype.ext (hf (congrArg Subtype.val e))
  have hβo : IsOpenMap β := fun S hS => by
    refine isOpen_induced_iff.2 ⟨_, (hfo.comp i.2.1.isOpenMap_subtype_val) S hS, ?_⟩
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, Subtype.ext e⟩,
      fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg Subtype.val e⟩⟩
  have hβO : MapsOrientation β (pullbackOrientation (subsetInclusion i.1) O)
      (pullbackOrientation (subsetInclusion j.1) O) := by
    refine mapsOrientation_pullbackOrientation_of_forall hβinj hβo
      (fun x y e => hf e) fun w y hw => ?_
    have e : (subsetInclusion j.1).comp β = f.comp (subsetInclusion i.1) := rfl
    rw [← singularChainPush_comp, e, singularChainPush_comp]
    exact hfO _ _ hw
  intro z x hz
  have e : g.comp (sectionMap p i) = (sectionMap p j).comp β :=
    ContinuousMap.ext fun y => (hcomm y.1).symm
  rw [e, singularChainPush_comp]
  exact mapsOrientation_gluedOrientation (f := sectionMap p) j _ (β x) (hβO z x hz)

end AlgebraicTopology
