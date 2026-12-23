/-
Theories with framed links on extended surfaces are symmetric monoidal functors.
-/
import Canon.Lemmas.Bordism.ExtendedTheory.LinkedCategory

/-!
# Theories with framed links as functors

A topological quantum field theory with framed links on the extended surfaces is given by linear
maps for the extended bordisms with framed links in them.  These maps are those of a symmetric
monoidal functor on the category of linked bordisms, whose objects are the extended surfaces and
whose morphisms are the classes of extended bordisms with a framed link, and every such functor
gives a theory.

## Main results

* `BordismB.exists_extendedLinkTQFT_iff_exists_braided`.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Published2 Published2.LinkedBordism Functor.LaxMonoidal

noncomputable section

namespace BordismB

attribute [local instance] Published2.LinkedBordism.category
  Published2.LinkedBordism.monoidalCategory Published2.LinkedBordism.symmetricCategory

variable {S T U S' T' : ExtendedSurface} {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)]
  [∀ S, Module ℂ (V S)]

namespace ExtendedLinkTQFT

variable (Z : ExtendedLinkTQFT V)

/-- The linear map of a class of linked bordisms. -/
def homMap (f : Published2.LinkedBordism.Hom S T) : V S →ₗ[ℂ] V T :=
  Quot.lift (fun W : LinkedBordism S T => Z.linkMap W.toExtendedBordismB W.link)
    (fun W W' h => by
      obtain ⟨hw, ψ, hψ, hin, hout, hL⟩ := h
      exact Z.linkMap_congr _ _ _ _ ψ hψ hin hout hw hL.symm) f

/-- The linear map of a composite. -/
theorem homMap_comp (f : Published2.LinkedBordism.Hom S T)
    (g : Published2.LinkedBordism.Hom T U) :
    Z.homMap (f.comp g) = Z.homMap g ∘ₗ Z.homMap f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  exact Z.linkMap_gluing _ _ _ _ _ _ _ _ (isGluing_toExtendedBordismB W W') rfl

/-- The linear map of a disjoint union. -/
theorem homMap_tensor (f : Published2.LinkedBordism.Hom S T)
    (g : Published2.LinkedBordism.Hom S' T') (x : V S) (y : V S') :
    Z.homMap (f.tensor g) (Z.tensor S S' (x ⊗ₜ[ℂ] y)) =
      Z.tensor T T' (Z.homMap f x ⊗ₜ[ℂ] Z.homMap g y) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  exact Z.linkMap_sum _ _ _ _ _ rfl x y

/-- On classes without links the linear map is that of the theory without links. -/
theorem homMap_ofExtended (W : ExtendedBordismB S T) :
    Z.homMap (.ofExtended (.of W)) = Z.map W :=
  Z.linkMap_empty W

/-- The linear map of the identity. -/
theorem homMap_id (S : ExtendedSurface) : Z.homMap (𝟙 S) = LinearMap.id :=
  (Z.homMap_ofExtended _).trans (Z.map_cylinder S)

/-- The functor of a theory with framed links. -/
def linkFunctor : ExtendedSurface ⥤ ModuleCat.{0} ℂ where
  obj S := ModuleCat.of ℂ (V S)
  map f := ModuleCat.ofHom (Z.homMap f)
  map_id S := congrArg ModuleCat.ofHom (Z.homMap_id S)
  map_comp f g := congrArg ModuleCat.ofHom (Z.homMap_comp f g)

/-- The monoidal structure of the functor of a theory with framed links. -/
def linkCoreMonoidal : Z.linkFunctor.CoreMonoidal where
  εIso := Z.unit.symm.toModuleIso
  μIso S T := (Z.tensor S T).toModuleIso
  μIso_hom_natural_left f U := ModuleCat.MonoidalCategory.tensor_ext fun x y =>
    ((Z.homMap_tensor f (𝟙 U) x y).trans (by rw [Z.homMap_id]; rfl)).symm
  μIso_hom_natural_right U f := ModuleCat.MonoidalCategory.tensor_ext fun x y =>
    ((Z.homMap_tensor (𝟙 U) f x y).trans (by rw [Z.homMap_id]; rfl)).symm
  associativity S T U := ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z =>
    (LinearMap.congr_fun (Z.homMap_ofExtended _) _).trans (Z.map_associator S T U x y z)
  left_unitality S := ModuleCat.MonoidalCategory.tensor_ext fun c x =>
    ((LinearMap.congr_fun (Z.homMap_ofExtended _) _).trans
      ((Z.map_leftUnitor S (Z.unit.symm c) x).trans
        (congrArg (· • x) (Z.unit.apply_symm_apply c)))).symm
  right_unitality S := ModuleCat.MonoidalCategory.tensor_ext fun x c =>
    ((LinearMap.congr_fun (Z.homMap_ofExtended _) _).trans
      ((Z.map_rightUnitor S x (Z.unit.symm c)).trans
        (congrArg (· • x) (Z.unit.apply_symm_apply c)))).symm

end ExtendedLinkTQFT

/-- **Theories with framed links are the symmetric monoidal functors** from the category of linked
bordisms to complex vector spaces; its objects are the extended surfaces, its morphisms the classes
of extended bordisms with a framed link.  Linear maps for the linked bordisms, with isomorphisms for
the disjoint unions and the empty surface, form a theory on the spaces `V S` exactly if they are
those of a symmetric monoidal functor `F`, for some identifications `e S` of the values of `F` with
the spaces `V S`. -/
theorem exists_extendedLinkTQFT_iff_exists_braided
    {map : ∀ S T : ExtendedSurface, LinkedBordism S T → (V S →ₗ[ℂ] V T)}
    {tensor : ∀ S T : ExtendedSurface, V S ⊗[ℂ] V T ≃ₗ[ℂ] V (S.sum T)}
    {unit : V ExtendedSurface.empty ≃ₗ[ℂ] ℂ} :
    (∃ Z : ExtendedLinkTQFT V,
        (∀ S T (W : LinkedBordism S T), Z.linkMap W.toExtendedBordismB W.link = map S T W) ∧
          Z.tensor = tensor ∧ Z.unit = unit) ↔
      ∃ (F : ExtendedSurface ⥤ ModuleCat.{0} ℂ) (_ : F.Braided) (e : ∀ S, F.obj S ≃ₗ[ℂ] V S),
        (∀ S T (W : LinkedBordism S T) (x : F.obj S),
          e T (F.map (LinkedBordism.Hom.mk W) x) = map S T W (e S x)) ∧
        (∀ S T (x : F.obj S) (y : F.obj T),
          e (S.sum T) (μ F S T (x ⊗ₜ[ℂ] y)) = tensor S T (e S x ⊗ₜ e T y)) ∧
        ∀ c : ℂ, unit (e ExtendedSurface.empty (ε F c)) = c := by
  constructor
  · rintro ⟨Z, hZ, rfl, rfl⟩
    let m : Z.linkFunctor.Monoidal := Z.linkCoreMonoidal.toMonoidal
    refine ⟨Z.linkFunctor, { m with braided := fun S T => ?_ }, fun S => LinearEquiv.refl ℂ (V S),
      fun S T W x => ?_, fun S T x y => rfl, fun c => Z.unit.apply_symm_apply c⟩
    · exact ModuleCat.MonoidalCategory.tensor_ext fun x y =>
        (LinearMap.congr_fun (Z.homMap_ofExtended _) _).trans (Z.map_braiding S T x y)
    · exact LinearMap.congr_fun (hZ S T W) x
  · rintro ⟨F, _, e, he, hμ, hε⟩
    have hu : ∀ v, e ExtendedSurface.empty (ε F (unit v)) = v := fun v => unit.injective (hε _)
    have hc : ∀ {S T} (W W' : LinkedBordism S T), W.IsEquivalent W' → map S T W = map S T W' := by
      refine fun {S T} W W' h => LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := (e S).surjective x
      rw [← he, ← he, LinkedBordism.Hom.mk_eq_mk h]
    have hg : ∀ {S T U} (W₁ : LinkedBordism S T) (W₂ : LinkedBordism T U) (X : LinkedBordism S U)
        (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier),
        W₁.toExtendedBordismB.IsGluing W₂.toExtendedBordismB X.toExtendedBordismB j₁ j₂ →
        (X.link : Set X.toBordismB.carrier) = j₁ '' (W₁.link : Set W₁.toBordismB.carrier) ∪
          j₂ '' (W₂.link : Set W₂.toBordismB.carrier) →
        map S U X = map T U W₂ ∘ₗ map S T W₁ := by
      refine fun {S T U} W₁ W₂ X j₁ j₂ h hL => LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := (e S).surjective x
      rw [LinearMap.comp_apply, ← he, ← he, ← he, ← LinkedBordism.Hom.mk_eq_mk
        (isEquivalent_of_isGluing h.1 hL (congrArg Published2.ExtendedSurface.Hom.weight
          ((LinkedBordism.of_comp W₁ W₂).trans h.of_comp_of)))]
      exact congrArg (e U) (congrArg (· x) (F.map_comp (LinkedBordism.Hom.mk W₁)
        (LinkedBordism.Hom.mk W₂)))
    have hs : ∀ {S S' T T'} (W : LinkedBordism S T) (W' : LinkedBordism S' T')
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) (W.toBordismB.sum W'.toBordismB).carrier),
        (L : Set (W.toBordismB.sum W'.toBordismB).carrier) =
          Sum.inl '' (W.link : Set W.toBordismB.carrier) ∪
            Sum.inr '' (W'.link : Set W'.toBordismB.carrier) → ∀ (x : V S) (y : V S'),
        map _ _ ⟨W.toExtendedBordismB.sum W'.toExtendedBordismB, L⟩ (tensor S S' (x ⊗ₜ[ℂ] y)) =
          tensor T T' (map S T W x ⊗ₜ[ℂ] map S' T' W' y) := by
      intro S S' T T' W W' L hL x y
      obtain rfl : L = (W.sum W').link := Skein.FramedLink.ext hL
      obtain ⟨x, rfl⟩ := (e S).surjective x
      obtain ⟨y, rfl⟩ := (e S').surjective y
      rw [← hμ, ← he, ← he, ← he, ← hμ]
      exact congrArg (e _) (congrArg (· (x ⊗ₜ[ℂ] y)) (μ_natural F (LinkedBordism.Hom.mk W)
        (LinkedBordism.Hom.mk W'))).symm
    have h0 : ∀ {A B C : Type} (f : A → C) (g : B → C), (∅ : Set C) = f '' ∅ ∪ g '' ∅ := fun f g =>
      ((congrArg₂ (· ∪ ·) (Set.image_empty f) (Set.image_empty g)).trans (Set.union_empty _)).symm
    refine ⟨{
      map := fun {S T} W => map S T ⟨W, ∅⟩
      tensor := tensor
      unit := unit
      map_congr := fun W W' ψ hψ hin hout hw =>
        hc _ _ ⟨hw, ψ, hψ, hin, hout, Set.image_empty ψ⟩
      map_gluing := fun W₁ W₂ X j₁ j₂ h => hg ⟨W₁, ∅⟩ ⟨W₂, ∅⟩ ⟨X, ∅⟩ j₁ j₂ h (h0 j₁ j₂)
      map_cylinder := fun S => ?_
      map_sum := fun W W' x y => hs ⟨W, ∅⟩ ⟨W', ∅⟩ ∅ (h0 _ _) x y
      map_associator := fun S T U x y z => ?_
      map_leftUnitor := fun S v x => ?_
      map_rightUnitor := fun S x v => ?_
      map_braiding := fun S T x y => ?_
      linkMap := fun {S T} W L => map S T ⟨W, L⟩
      linkMap_empty := fun _ => rfl
      linkMap_congr := fun W W' L L' ψ hψ hin hout hw hL =>
        hc ⟨W, L⟩ ⟨W', L'⟩ ⟨hw, ψ, hψ, hin, hout, hL.symm⟩
      linkMap_gluing := fun W₁ L₁ W₂ L₂ X L j₁ j₂ h hL =>
        hg ⟨W₁, L₁⟩ ⟨W₂, L₂⟩ ⟨X, L⟩ j₁ j₂ h hL
      linkMap_sum := fun W L W' L' L'' hL x y => hs ⟨W, L⟩ ⟨W', L'⟩ L'' hL x y },
      fun _ _ _ => rfl, rfl, rfl⟩
    · refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := (e S).surjective x
      rw [← he]
      exact congrArg (e S) (congrArg (· x) (F.map_id S))
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      obtain ⟨y, rfl⟩ := (e T).surjective y
      obtain ⟨z, rfl⟩ := (e U).surjective z
      rw [← hμ, ← hμ, ← hμ, ← hμ, ← he]
      exact congrArg (e _) (congrArg (· ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) (associativity F S T U))
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      conv_lhs => rw [← hu v, ← hμ, ← he]
      exact (congrArg (e S) (congrArg (· (unit v ⊗ₜ[ℂ] x)) (left_unitality F S))).symm.trans
        (map_smul (e S) _ _)
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      conv_lhs => rw [← hu v, ← hμ, ← he]
      exact (congrArg (e S) (congrArg (· (x ⊗ₜ[ℂ] unit v)) (right_unitality F S))).symm.trans
        (map_smul (e S) _ _)
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      obtain ⟨y, rfl⟩ := (e T).surjective y
      rw [← hμ, ← hμ, ← he]
      exact congrArg (e _) (congrArg (· (x ⊗ₜ[ℂ] y)) (Functor.LaxBraided.braided (F := F) S T))

end BordismB
