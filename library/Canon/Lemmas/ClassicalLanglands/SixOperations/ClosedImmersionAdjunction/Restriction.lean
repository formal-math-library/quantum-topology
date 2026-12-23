import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesExact

/-!
# Direct image of modules along a closed embedding

Let `f : X ⟶ Y` be a closed embedding and `R` a sheaf of rings on `Y`. The direct image of an
`f⁻¹R`-module has the stalks of the module on the image and none outside, so it is exact and
`f⁻¹ f_*` is the identity.

## Main results

* `ClassicalLanglands.bijective_pushforwardStalk`: the stalks at the image.
* `ClassicalLanglands.isZero_stalkAb_pushforward`: the stalks off the image.
* `ClassicalLanglands.isIso_inverseImageModulesAdjunction_counit`: `f⁻¹ f_* = id`.
* `ClassicalLanglands.preservesFiniteLimits_colimits_inverseImagePushforward`: exactness.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite SheafOfModules Limits

namespace ClassicalLanglands

open DerivedTensor

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (N : SheafOfModules.{u} (inverseImageRing f R.obj))

/-- From the stalk of the direct image at `f x` to the stalk at `x`. -/
def pushforwardStalk (x : X) : (stalkAb R (f x)).obj ((inverseImagePushforward f R).obj N) →+
    (stalkAb (inverseImageRing f R.obj) x).obj N :=
  adjunctStalk (𝟙 ((inverseImagePushforward f R).obj N)) x

lemma pushforwardStalk_germ {V : Opens Y} (x : X) (hV : f x ∈ V)
    (s : N.val.obj (op ((Opens.map f).obj V))) :
    pushforwardStalk f N x (stalkGerm ((inverseImagePushforward f R).obj N) V (f x) hV s) =
      stalkGerm N ((Opens.map f).obj V) x hV s :=
  adjunctStalk_germ _ x hV _

variable {f} in
lemma pushforwardStalk_natural {N' : SheafOfModules.{u} (inverseImageRing f R.obj)} (g : N ⟶ N')
    (x : X) (t : (stalkAb R (f x)).obj ((inverseImagePushforward f R).obj N)) :
    pushforwardStalk f N' x ((stalkAb R (f x)).map ((inverseImagePushforward f R).map g) t) =
      (stalkAb (inverseImageRing f R.obj) x).map g (pushforwardStalk f N x t) := by
  obtain ⟨V, hV, s, rfl⟩ := exists_stalkGerm_eq t
  refine (congrArg _ (stalkAb_map_stalkGerm _ V (f x) hV s)).trans ?_
  refine (pushforwardStalk_germ f N' x hV _).trans ?_
  refine Eq.trans ?_ (congrArg _ (pushforwardStalk_germ f N x hV s)).symm
  exact (stalkAb_map_stalkGerm g ((Opens.map f).obj V) x hV s).symm

variable {f}

/-- On a closed embedding the stalk of the direct image at an image point is the stalk. -/
theorem bijective_pushforwardStalk (hf : Topology.IsInducing f) (x : X) :
    Function.Bijective (pushforwardStalk f N x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨V, hV, s, rfl⟩ := exists_stalkGerm_eq t
    have ht : stalkGerm N ((Opens.map f).obj V) x hV s = 0 :=
      (pushforwardStalk_germ f N x hV s).symm.trans ht
    obtain ⟨W, hW, i, j, h⟩ := TopCat.Presheaf.germ_eq N.val.presheaf (U := (Opens.map f).obj V) (V := (Opens.map f).obj V) x hV hV s 0
      (ht.trans (map_zero _).symm)
    obtain ⟨W', hW'o, hW'⟩ := hf.isOpen_iff.1 W.isOpen
    let V' : Opens Y := V ⊓ ⟨W', hW'o⟩
    have hle : (Opens.map f).obj V' ≤ W := fun y hy => (Set.ext_iff.1 hW' y).1 hy.2
    have hV' : f x ∈ V' := ⟨hV, (Set.ext_iff.1 hW' x).2 hW⟩
    rw [← map_zero (stalkGerm ((inverseImagePushforward f R).obj N) V' (f x) hV')]
    refine (TopCat.Presheaf.germ_res_apply ((inverseImagePushforward f R).obj N).val.presheaf
      (homOfLE (inf_le_left : V' ≤ V)) (f x) hV' s).symm.trans ?_
    refine congrArg (stalkGerm ((inverseImagePushforward f R).obj N) V' (f x) hV') ?_
    have h' := congrArg (N.val.presheaf.map (homOfLE hle).op) h
    rw [map_zero, map_zero] at h'
    exact (ConcreteCategory.congr_hom (N.val.presheaf.map_comp i.op (homOfLE hle).op) s).trans h'
  · obtain ⟨U, hU, s, rfl⟩ := exists_stalkGerm_eq t
    obtain ⟨W', hW'o, hW'⟩ := hf.isOpen_iff.1 U.isOpen
    let V : Opens Y := ⟨W', hW'o⟩
    have hle : (Opens.map f).obj V ≤ U := fun y hy => (Set.ext_iff.1 hW' y).1 hy
    have hV : f x ∈ V := (Set.ext_iff.1 hW' x).2 hU
    exact ⟨stalkGerm ((inverseImagePushforward f R).obj N) V (f x) hV
      (N.val.presheaf.map (homOfLE hle).op s), (pushforwardStalk_germ f N x hV _).trans
        (TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE hle) x hV s)⟩

/-- Off a closed image the direct image has no stalk. -/
theorem isZero_stalkAb_pushforward (hf : IsClosed (Set.range f)) {y : Y} (hy : y ∉ Set.range f) :
    IsZero ((stalkAb R y).obj ((inverseImagePushforward f R).obj N)) := by
  have : ∀ t : (stalkAb R y).obj ((inverseImagePushforward f R).obj N), t = 0 := fun t => by
    obtain ⟨V, hV, s, rfl⟩ := exists_stalkGerm_eq t
    let V' : Opens Y := V ⊓ ⟨(Set.range f)ᶜ, hf.isOpen_compl⟩
    have hV' : y ∈ V' := ⟨hV, hy⟩
    rw [← map_zero (stalkGerm ((inverseImagePushforward f R).obj N) V' y hV')]
    refine (TopCat.Presheaf.germ_res_apply ((inverseImagePushforward f R).obj N).val.presheaf
      (homOfLE (inf_le_left : V' ≤ V)) y hV' s).symm.trans ?_
    exact congrArg (stalkGerm ((inverseImagePushforward f R).obj N) V' y hV')
      (stalkGerm_ext fun x hx => absurd (Set.mem_range_self x) hx.2)
  exact (IsZero.iff_id_eq_zero _).2 (AddCommGrpCat.ext this)

/-- The counit, on stalks, is the identification of the stalks. -/
lemma stalkAb_map_counit (x : X)
    (t : (stalkAb R (f x)).obj ((inverseImagePushforward f R).obj N)) :
    (stalkAb (inverseImageRing f R.obj) x).map ((inverseImageModulesAdjunction f R).counit.app N)
        (inverseImageStalkMap f ((inverseImagePushforward f R).obj N) x t) =
      pushforwardStalk f N x t := by
  obtain ⟨V, hV, s, rfl⟩ := exists_stalkGerm_eq t
  refine (congrArg _ (inverseImageStalkMap_germ f _ x hV s)).trans ?_
  refine (stalkAb_map_stalkGerm _ ((Opens.map f).obj V) x hV _).trans ?_
  exact stalkGerm_inverseImageDesc_app (𝟙 ((inverseImagePushforward f R).obj N))
    (moduleToGerms f _ le_rfl s) x hV

/-- **`f⁻¹ f_*` is the identity** for an embedding. -/
theorem isIso_inverseImageModulesAdjunction_counit (hf : Topology.IsInducing f) :
    IsIso ((inverseImageModulesAdjunction f R).counit.app N) :=
  isIso_of_stalkAb _ fun x => by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine (Function.Bijective.of_comp_iff _
      (bijective_inverseImageStalkMap f ((inverseImagePushforward f R).obj N) x)).1 ?_
    have e := funext fun t => stalkAb_map_counit N x t
    exact (congrArg Function.Bijective e).mpr (bijective_pushforwardStalk N hf x)

variable (R) in
/-- The stalk of the direct image at an image point, as a functor. -/
def pushforwardStalkIso (hf : Topology.IsInducing f) (x : X) :
    inverseImagePushforward f R ⋙ stalkAb R (f x) ≅ stalkAb (inverseImageRing f R.obj) x :=
  NatIso.ofComponents (fun N =>
    (AddEquiv.ofBijective _ (bijective_pushforwardStalk N hf x)).toAddCommGrpIso) fun {N _} g =>
      AddCommGrpCat.ext fun t => pushforwardStalk_natural N g x t

variable (R) in
/-- Direct image along a closed embedding keeps short exact sequences. -/
theorem shortExact_map_inverseImagePushforward (hf : Topology.IsClosedEmbedding f)
    (S : ShortComplex (SheafOfModules.{u} (inverseImageRing f R.obj))) (hS : S.ShortExact) :
    (S.map (inverseImagePushforward f R)).ShortExact :=
  (shortExact_iff_stalkAb _).2 fun y => by
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      exact ShortComplex.shortExact_of_iso
        (S.mapNatIso (pushforwardStalkIso R hf.isInducing x)).symm
        ((shortExact_iff_stalkAb S).1 hS x)
    · have h₁ := isZero_stalkAb_pushforward S.X₁ hf.isClosed_range hy
      have h₂ := isZero_stalkAb_pushforward S.X₂ hf.isClosed_range hy
      have h₃ := isZero_stalkAb_pushforward S.X₃ hf.isClosed_range hy
      exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ h₂)
        ⟨fun _ _ _ => h₁.eq_of_tgt _ _⟩ ⟨fun _ _ _ => h₃.eq_of_src _ _⟩

variable (R) in
/-- **Direct image along a closed embedding is exact.** -/
theorem preservesFiniteLimits_colimits_inverseImagePushforward
    (hf : Topology.IsClosedEmbedding f) :
    PreservesFiniteLimits (inverseImagePushforward f R) ∧
      PreservesFiniteColimits (inverseImagePushforward f R) :=
  ((inverseImagePushforward f R).exact_tfae.out 0 3).1
    fun S hS => shortExact_map_inverseImagePushforward R hf S hS

end ClassicalLanglands

end
