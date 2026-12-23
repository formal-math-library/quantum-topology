import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesAdjunction

/-!
# Inverse image of modules is exact

The stalk of `f⁻¹M` at `x` is the stalk of `M` at `f x`, naturally in `M`, so `f⁻¹` is exact.

* `ClassicalLanglands.inverseImageModulesStalkIso`: `M_(f x) ≅ (f⁻¹M)_x`.
* `ClassicalLanglands.shortExact_map_inverseImageModules`: `f⁻¹` keeps short exact sequences.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite SheafOfModules Limits

namespace ClassicalLanglands

open DerivedTensor

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})

section

variable {R} (M : SheafOfModules.{u} R) (x : X)

/-- From germs at the image of a point to germs of the inverse image. -/
def inverseImageStalkMap :
    stalkObj M.val (f x) →+ (stalkAb (inverseImageRing f R.obj) x).obj (inverseImageModule f M) :=
  adjunctStalk (inverseImageUnitModule f M) x

lemma inverseImageStalkMap_germ {V : Opens Y} (hV : f x ∈ V) (m : M.val.obj (op V)) :
    inverseImageStalkMap f M x (moduleGerm M.val V (f x) hV m) =
      stalkGerm (inverseImageModule f M) ((Opens.map f).obj V) x hV (moduleToGerms f M le_rfl m) :=
  adjunctStalk_germ (inverseImageUnitModule f M) x hV m

/-- The value at a point of a germ of the inverse image. -/
def inverseImageStalkValue :
    (stalkAb (inverseImageRing f R.obj) x).obj (inverseImageModule f M) →+ stalkObj M.val (f x) :=
  stalkDesc (P := (inverseImageModule f M).val.presheaf)
    (fun U hx => AddMonoidHom.mk' (fun s : germSubmodule f M U => s.1 ⟨x, hx⟩) fun _ _ => rfl)
    fun _ _ _ _ _ _ => rfl

lemma inverseImageStalkValue_germ {U : Opens X} (hx : x ∈ U) (s : germSubmodule f M U) :
    inverseImageStalkValue f M x (stalkGerm (inverseImageModule f M) U x hx s) = s.1 ⟨x, hx⟩ :=
  stalkDesc_germ (P := (inverseImageModule f M).val.presheaf) _ _ U hx s

theorem bijective_inverseImageStalkMap : Function.Bijective (inverseImageStalkMap f M x) := by
  refine Function.bijective_iff_has_inverse.2 ⟨inverseImageStalkValue f M x, fun t => ?_,
    fun t => ?_⟩
  · obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf t
    exact (congrArg _ (inverseImageStalkMap_germ f M x hV m)).trans
      (inverseImageStalkValue_germ f M x hV (moduleToGerms f M le_rfl m))
  · obtain ⟨U, hx, s, rfl⟩ := exists_stalkGerm_eq t
    obtain ⟨W, V, m, hxW, hm⟩ := (s : germSubmodule f M U).2 x hx
    refine (congrArg _ ((inverseImageStalkValue_germ f M x hx s).trans (hm.2.2 x hxW))).trans ?_
    refine (inverseImageStalkMap_germ f M x (hm.2.1 hxW) m).trans ?_
    refine (TopCat.Presheaf.germ_res_apply (inverseImageModule f M).val.presheaf
      (homOfLE hm.2.1) x hxW _).symm.trans ?_
    refine (congrArg _ ?_).trans (TopCat.Presheaf.germ_res_apply
      (inverseImageModule f M).val.presheaf (homOfLE hm.1) x hxW s)
    exact Subtype.ext (funext fun y => (hm.2.2 y.1 y.2).symm)

end

/-- The stalk of `f⁻¹M` at `x` is the stalk of `M` at `f x`. -/
def inverseImageModulesStalkIso (x : X) :
    stalkAb R (f x) ≅ inverseImageModules f R ⋙ stalkAb (inverseImageRing f R.obj) x :=
  NatIso.ofComponents (fun M => (AddEquiv.ofBijective _
    (bijective_inverseImageStalkMap f M x)).toAddCommGrpIso) fun {M M'} g => by
      refine AddCommGrpCat.ext fun t => ?_
      obtain ⟨V, hV, m, rfl⟩ := exists_stalkGerm_eq t
      refine (congrArg (inverseImageStalkMap f M' x)
        (stalkAb_map_stalkGerm g V (f x) hV m)).trans ?_
      refine (inverseImageStalkMap_germ f M' x hV _).trans ?_
      refine Eq.trans ?_ (congrArg ((stalkAb _ x).map (inverseImageMap f g))
        (inverseImageStalkMap_germ f M x hV m)).symm
      refine Eq.trans ?_ (stalkAb_map_stalkGerm (inverseImageMap f g) _ x hV _).symm
      exact congrArg _ (Subtype.ext (funext fun y => (moduleStalk_map_germ g.val y.2 m).symm))

instance : (inverseImageModules f R).IsLeftAdjoint :=
  (inverseImageModulesAdjunction f R).isLeftAdjoint

instance : (inverseImagePushforward f R).IsRightAdjoint :=
  (inverseImageModulesAdjunction f R).isRightAdjoint

instance : (inverseImagePushforward f R).Additive where
  map_add := rfl

instance : (inverseImageModules f R).Additive :=
  (inverseImageModulesAdjunction f R).left_adjoint_additive

/-- Inverse image keeps short exact sequences. -/
theorem shortExact_map_inverseImageModules (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) : (S.map (inverseImageModules f R)).ShortExact :=
  (shortExact_iff_stalkAb _).2 fun x => ShortComplex.shortExact_of_iso
    (S.mapNatIso (inverseImageModulesStalkIso f R x))
    ((shortExact_iff_stalkAb S).1 hS (f x))

theorem preservesFiniteLimits_colimits_inverseImageModules :
    PreservesFiniteLimits (inverseImageModules f R) ∧
      PreservesFiniteColimits (inverseImageModules f R) :=
  ((inverseImageModules f R).exact_tfae.out 0 3).1
    fun S hS => shortExact_map_inverseImageModules f R S hS

instance : PreservesFiniteLimits (inverseImageModules f R) :=
  (preservesFiniteLimits_colimits_inverseImageModules f R).1

instance : PreservesFiniteColimits (inverseImageModules f R) :=
  (preservesFiniteLimits_colimits_inverseImageModules f R).2

end ClassicalLanglands
