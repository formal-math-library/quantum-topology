/-
Field theories with framed links carried between the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.CylinderCopy
import Canon.Bridge.Proofs.BHMV.LinkedSum
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Bordism.ExtendedTQFT
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Vectors
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Join
import Canon.Other.Proofs.TQFT.Weighted.FieldTheory
import Canon.WRT.TQFT

/-!
# The field theory of the other part of the library as one of this library

A field theory on linked bordisms whose spaces are those of a universal construction, together
with isomorphisms from the spaces `WRT.StateSpace p A S` that carry vectors to vectors, gives a
topological quantum field theory with framed links on the spaces `WRT.StateSpace p A S`.  Equal
but not identical surfaces of the other part of the library are compared by `cast`.

## Main results

* `Canon.LinkedBordism.sum_withEmptySource_isEquivalent_join`: a disjoint union of two fillings is
  the two side by side.
* `WRT.exists_extendedLinkTQFT_of_linkedFieldTheory`: the theory, with its action on vectors.
-/

open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace Canon

namespace LinkedBordism

variable {S S' T T' : ExtendedSurface}

/-- Moving a linked bordism to equal surfaces commutes with emptying the incoming end. -/
theorem cast_withEmptySource (hS : S = S') (hT : T = T') [IsEmpty S.surface.carrier]
    [IsEmpty S'.surface.carrier] (x : LinkedBordism S T) :
    (cast (congrArg₂ LinkedBordism hS hT) x).withEmptySource =
      cast (congrArg₂ LinkedBordism rfl hT) x.withEmptySource := by
  subst hS hT
  rfl

/-- Moving the outgoing end of a bordism from the empty surface onto the empty surface empties
it. -/
theorem cast_isEquivalent_withEmptyTarget (hT : T = ExtendedSurface.empty)
    [IsEmpty T.surface.carrier] (x : LinkedBordism ExtendedSurface.empty T) :
    (cast (congrArg₂ LinkedBordism rfl hT) x).IsEquivalent x.withEmptyTarget := by
  subst hT
  exact x.withEmptyTarget_isEquivalent.symm

/-- Two fillings in a disjoint union are the two side by side. -/
theorem sum_withEmptySource_isEquivalent_join [IsEmpty S.surface.carrier]
    [IsEmpty S'.surface.carrier] [IsEmpty (S.disjointUnion S').surface.carrier]
    (x : LinkedBordism S T) (y : LinkedBordism S' T') :
    (x.sum y).withEmptySource.IsEquivalent (x.withEmptySource.join y.withEmptySource) := by
  refine IsEquivalent.symm ((cylinder_comp _ _
    (preservesLagrangian_of_isEmpty (by infer_instance) _) _).trans ?_)
  refine isEquivalent_of_support_eq rfl (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
    (fun p => isEmptyElim p) (fun _ => .rfl) ?_
  exact (congrArg (fun f => f '' _) tangentMap_id).trans (Set.image_id _)

end LinkedBordism

namespace bhmvSpace

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S S' T T' U : ExtendedSurface}

/-- The spaces of equal surfaces are isomorphic. -/
def castEquiv (h : S = T) : bhmvSpace θ S ≃ₗ[ℂ] bhmvSpace θ T :=
  h ▸ LinearEquiv.refl ℂ _

/-- Moving twice is moving once. -/
theorem castEquiv_castEquiv (h : S = T) (h' : T = U) (v : bhmvSpace θ S) :
    castEquiv h' (castEquiv h v) = castEquiv (h.trans h') v := by
  subst h h'
  rfl

/-- Moving back undoes moving. -/
theorem castEquiv_eq_iff (h : S = T) (v : bhmvSpace θ S) (w : bhmvSpace θ T) :
    castEquiv h v = w ↔ v = castEquiv h.symm w := by
  subst h
  exact Iff.rfl

/-- The vector of a moved bordism. -/
theorem castEquiv_vector (h : S = T) (x : LinkedBordism ExtendedSurface.empty S) :
    castEquiv h (vector θ x) = vector θ (cast (congrArg₂ LinkedBordism rfl h) x) := by
  subst h
  rfl

/-- The map of a moved bordism. -/
theorem map_castEquiv (F : LinkedFieldTheory ℂ (bhmvSpace θ)) (hS : S = S') (hT : T = T')
    (x : LinkedBordism S T) (v : bhmvSpace θ S') :
    F.map x (castEquiv hS.symm v) =
      castEquiv hT.symm (F.map (cast (congrArg₂ LinkedBordism hS hT) x) v) := by
  subst hS hT
  rfl

/-- The map of a cylinder between moved surfaces is that of the same diffeomorphism. -/
theorem map_cylinder_castEquiv (F : LinkedFieldTheory ℂ (bhmvSpace θ)) (hS : S = S') (hT : T = T')
    (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg : IsOrientationPreserving S.surface.orientation T.surface.orientation g)
    (g' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hg' : IsOrientationPreserving S'.surface.orientation T'.surface.orientation g')
    (h : ∀ x y, HEq x y → HEq (g x) (g' y)) (v : bhmvSpace θ S') :
    F.map (LinkedBordism.cylinder g hg) (castEquiv hS.symm v) =
      castEquiv hT.symm (F.map (LinkedBordism.cylinder g' hg') v) := by
  subst hS hT
  obtain rfl : g = g' := Diffeomorph.ext fun x => eq_of_heq (h x x HEq.rfl)
  rfl

/-- A moved first factor. -/
theorem tensor_castEquiv_left (F : LinkedFieldTheory ℂ (bhmvSpace θ)) (h : S = S')
    (v : bhmvSpace θ S) (w : bhmvSpace θ T) :
    F.tensor S' T (castEquiv h v ⊗ₜ w) =
      castEquiv (congrArg (fun P => P.disjointUnion T) h) (F.tensor S T (v ⊗ₜ w)) := by
  subst h
  rfl

/-- A moved second factor. -/
theorem tensor_castEquiv_right (F : LinkedFieldTheory ℂ (bhmvSpace θ)) (h : T = T')
    (v : bhmvSpace θ S) (w : bhmvSpace θ T) :
    F.tensor S T' (v ⊗ₜ castEquiv h w) =
      castEquiv (congrArg (fun P => S.disjointUnion P) h) (F.tensor S T (v ⊗ₜ w)) := by
  subst h
  rfl

end bhmvSpace

end Canon

namespace WRT

open BordismB
open Canon.bhmvSpace (castEquiv castEquiv_castEquiv castEquiv_eq_iff castEquiv_vector
  map_castEquiv map_cylinder_castEquiv tensor_castEquiv_left tensor_castEquiv_right)

/-- **The theory of the other part of the library, on the spaces of this one.** A field theory on linked
bordisms that composes vectors and puts them side by side, and isomorphisms carrying the vectors
of fillings to vectors, give a theory with framed links that glues vectors, multiplies them side
by side and takes a closed bordism to its value. -/
theorem exists_extendedLinkTQFT_of_linkedFieldTheory (p : ℕ) (A : ℂˣ)
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ {W W'}, Canon.LinkedBordism.IsEquivalent W W' → θ W = θ W')
    (e : ∀ S : ExtendedSurface, StateSpace p A S ≃ₗ[ℂ] Canon.bhmvSpace θ S.toOther)
    (he : ∀ (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
      e S (StateSpace.mk p A M L) = Canon.bhmvSpace.vector θ (M.toLinked L).withEmptySource)
    (hvalue : ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier]
      (X : ExtendedBordismB E ExtendedSurface.empty)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      IsExtendedValue p A X L z → θ (X.toLinked L).withEmptySource.withEmptyTarget = z)
    (F : Canon.LinkedFieldTheory ℂ (Canon.bhmvSpace θ))
    (hmap : ∀ {S T} (M : Canon.LinkedBordism S T)
      (x : Canon.LinkedBordism Canon.ExtendedSurface.empty S),
      F.map M (Canon.bhmvSpace.vector θ x) = Canon.bhmvSpace.vector θ (x.comp M))
    (hunit : ∀ W, F.unit (Canon.bhmvSpace.vector θ W) = θ W)
    (hjoin : ∀ {S S'} (x : Canon.LinkedBordism Canon.ExtendedSurface.empty S)
      (y : Canon.LinkedBordism Canon.ExtendedSurface.empty S'),
      F.tensor S S' (Canon.bhmvSpace.vector θ x ⊗ₜ Canon.bhmvSpace.vector θ y) =
        Canon.bhmvSpace.vector θ (x.join y)) :
    ∃ Z : ExtendedLinkTQFT (StateSpace p A),
      (∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
          (LW : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (E : ExtendedSurface)
          [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
          (LM : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (X : ExtendedBordismB E S')
          (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
          (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
          (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
          M.IsGluing W X j₁ j₂ →
          (LX : Set X.toBordismB.carrier) =
            j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' (LW : Set W.toBordismB.carrier) →
          Z.linkMap W LW (StateSpace.mk p A M LM) = StateSpace.mk p A X LX) ∧
      (∀ (S S' E E' : ExtendedSurface) [IsEmpty E.surface.carrier]
          [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (M' : ExtendedBordismB E' S')
          (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
          (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
          (L'' : Set (M.sum M').toBordismB.carrier) =
            Sum.inl '' (L : Set M.toBordismB.carrier) ∪
              Sum.inr '' (L' : Set M'.toBordismB.carrier) →
          Z.tensor S S' (StateSpace.mk p A M L ⊗ₜ[ℂ] StateSpace.mk p A M' L') =
            StateSpace.mk p A (M.sum M') L'') ∧
      ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier]
        (X : ExtendedBordismB E ExtendedSurface.empty)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
        IsExtendedValue p A X L z → Z.unit (StateSpace.mk p A X L) = z := by
  let lmap : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'),
      Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier →
        (StateSpace p A S →ₗ[ℂ] StateSpace p A S') := fun {S S'} W L =>
    (e S').symm.toLinearMap ∘ₗ F.map (W.toLinked L) ∘ₗ (e S).toLinearMap
  let tens : ∀ S S' : ExtendedSurface,
      StateSpace p A S ⊗[ℂ] StateSpace p A S' ≃ₗ[ℂ] StateSpace p A (S.sum S') := fun S S' =>
    (TensorProduct.congr (e S) (e S')).trans ((F.tensor S.toOther S'.toOther).trans
      ((castEquiv (ExtendedSurface.toOther_sum S S').symm).trans (e (S.sum S')).symm))
  let unit : StateSpace p A ExtendedSurface.empty ≃ₗ[ℂ] ℂ :=
    (e ExtendedSurface.empty).trans ((castEquiv ExtendedSurface.toOther_empty).trans F.unit)
  have hl : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) v,
      e S' (lmap W L v) = F.map (W.toLinked L) (e S v) := fun W L v =>
    LinearEquiv.apply_symm_apply _ _
  have ht : ∀ {S S' : ExtendedSurface} (v : StateSpace p A S) (w : StateSpace p A S'),
      e (S.sum S') (tens S S' (v ⊗ₜ w)) =
        castEquiv (ExtendedSurface.toOther_sum S S').symm
          (F.tensor S.toOther S'.toOther (e S v ⊗ₜ e S' w)) := fun v w => by
    simp [tens]
  have hsum : ∀ {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (W' : ExtendedBordismB S' T')
      (L' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier)
      (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (W.sum W').toBordismB.carrier),
      (L'' : Set (W.sum W').toBordismB.carrier) =
        Sum.inl '' (L : Set W.toBordismB.carrier) ∪ Sum.inr '' (L' : Set W'.toBordismB.carrier) →
      ∀ (x : StateSpace p A S) (y : StateSpace p A S'),
        lmap (W.sum W') L'' (tens S S' (x ⊗ₜ[ℂ] y)) =
          tens T T' (lmap W L x ⊗ₜ[ℂ] lmap W' L' y) := by
    intro S S' T T' W L W' L' L'' hK x y
    refine (e (T.sum T')).injective ?_
    rw [hl, ht, ht, hl, hl, map_castEquiv F (ExtendedSurface.toOther_sum S S')
      (ExtendedSurface.toOther_sum T T'),
      F.map_congr (ExtendedBordismB.toLinked_sum_isEquivalent W W' hK)]
    exact congrArg _ (LinearMap.congr_fun (F.map_sum (W.toLinked L) (W'.toLinked L')) _)
  have hcyl : ∀ {S S' : ExtendedSurface}
      (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
      (hg : S.surface.orientation.Preserves S'.surface.orientation g) v,
      e S' (lmap (ExtendedBordismB.mappingCylinder g hg) ∅ v) =
        F.map (Canon.LinkedBordism.cylinder (S := S.toOther) (T := S'.toOther) g
          ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hg)) (e S v) := fun g hg v => by
    rw [hl, F.map_congr
      (ExtendedBordismB.cylinder_isEquivalent_toLinked_mappingCylinder g hg).symm]
  let Z : ExtendedLinkTQFT (StateSpace p A) :=
    { map := fun W => lmap W ∅
      tensor := tens
      unit := unit
      map_congr := fun W W' ψ hψ hin hout hw => by
        show _ ∘ₗ F.map _ ∘ₗ _ = _ ∘ₗ F.map _ ∘ₗ _
        rw [F.map_congr (ExtendedBordismB.toLinked_isEquivalent ψ hψ hin hout hw
          (K := ∅) (K' := ∅) (by simp [Skein.FramedLink.coe_empty]))]
      map_gluing := fun {S S' S''} W₁ W₂ X j₁ j₂ h => LinearMap.ext fun v => by
        refine (e S'').injective ?_
        rw [hl, LinearMap.comp_apply, hl, hl, ← F.map_congr (h.toLinked_comp_isEquivalent
          (K₁ := ∅) (K₂ := ∅) (K := ∅) (by simp [Skein.FramedLink.coe_empty])), F.map_comp]
        rfl
      map_cylinder := fun S => LinearMap.ext fun v => by
        refine (e S).injective ?_
        refine (hl _ _ _).trans ?_
        rw [← F.map_congr (ExtendedBordismB.cylinder_isEquivalent_toLinked_cylinder S)]
        exact LinearMap.congr_fun (F.map_id S.toOther) _
      map_sum := fun W W' x y => hsum W ∅ W' ∅ ∅
        (by simp [Skein.FramedLink.coe_empty]; rfl) x y
      map_associator := fun S S' S'' x y z => by
        refine (e _).injective ?_
        refine (hcyl _ _ _).trans ?_
        rw [ht, ht, ht, ht, tensor_castEquiv_left, tensor_castEquiv_right,
          castEquiv_castEquiv, castEquiv_castEquiv]
        have hA : ((S.sum S').sum S'').toOther =
            (S.toOther.disjointUnion S'.toOther).disjointUnion S''.toOther := by
          rw [ExtendedSurface.toOther_sum, ExtendedSurface.toOther_sum]
        have hB : (S.sum (S'.sum S'')).toOther =
            S.toOther.disjointUnion (S'.toOther.disjointUnion S''.toOther) := by
          rw [ExtendedSurface.toOther_sum, ExtendedSurface.toOther_sum]
        refine (map_cylinder_castEquiv F hA hB _ _
          (Diffeomorph.sumAssoc (𝓡 2) S.toOther.surface.carrier ∞ S'.toOther.surface.carrier
            S''.toOther.surface.carrier)
          (Canon.isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp))
          (fun a b h => ?_) _).trans ?_
        rotate_left
        · exact congrArg _ (F.map_sumAssoc _ _ _ _ _ _)
        · obtain rfl := eq_of_heq h
          rcases a with (a | a) | a <;> exact HEq.rfl
      map_leftUnitor := fun S v x => by
        refine (e S).injective ?_
        obtain ⟨v', hv⟩ : ∃ v', e ExtendedSurface.empty v =
            castEquiv ExtendedSurface.toOther_empty.symm v' :=
          ⟨castEquiv ExtendedSurface.toOther_empty (e _ v), by
            rw [← castEquiv_eq_iff]⟩
        have hu : unit v = F.unit v' := by
          simp [unit, hv, castEquiv_castEquiv]
          rfl
        have hA : (ExtendedSurface.empty.sum S).toOther =
            Canon.ExtendedSurface.empty.disjointUnion S.toOther := by
          rw [ExtendedSurface.toOther_sum, ExtendedSurface.toOther_empty]
        refine (hcyl _ _ _).trans ?_
        rw [ht, hv, tensor_castEquiv_left, castEquiv_castEquiv, map_smul, hu]
        refine (map_cylinder_castEquiv F hA rfl _ _
          ((Diffeomorph.sumComm (𝓡 2) Canon.ExtendedSurface.empty.surface.carrier ∞
            S.toOther.surface.carrier).trans (Diffeomorph.sumEmpty (𝓡 2) S.toOther.surface.carrier
              (M' := Canon.ExtendedSurface.empty.surface.carrier) ∞))
          (Canon.IsOrientationPreserving.trans_diffeomorph
            (X := (Canon.ExtendedSurface.empty.disjointUnion S.toOther).surface)
            (Y := (S.toOther.disjointUnion Canon.ExtendedSurface.empty).surface)
            (Z := S.toOther.surface) (Canon.isOrientationPreserving_sumComm _ _ (n := ∞))
            (Canon.isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)))
          (fun a b h => ?_) _).trans ?_
        rotate_left
        · rw [← F.map_congr (Canon.LinkedBordism.cylinder_comp_cylinder
            (S := Canon.ExtendedSurface.empty.disjointUnion S.toOther)
            (T := S.toOther.disjointUnion Canon.ExtendedSurface.empty)
            _ (Canon.isOrientationPreserving_sumComm _ _ (n := ∞))
            _ (Canon.isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
            (Canon.ExtendedSurface.preservesLagrangian_sumEmpty _)), F.map_comp,
            LinearMap.comp_apply, F.map_sumComm, F.map_sumEmpty]
          rfl
        · obtain rfl := eq_of_heq h
          rcases a with a | a
          · exact isEmptyElim a
          · exact HEq.rfl
      map_rightUnitor := fun S x v => by
        refine (e S).injective ?_
        obtain ⟨v', hv⟩ : ∃ v', e ExtendedSurface.empty v =
            castEquiv ExtendedSurface.toOther_empty.symm v' :=
          ⟨castEquiv ExtendedSurface.toOther_empty (e _ v), by
            rw [← castEquiv_eq_iff]⟩
        have hu : unit v = F.unit v' := by
          simp [unit, hv, castEquiv_castEquiv]
          rfl
        have hA : (S.sum ExtendedSurface.empty).toOther =
            S.toOther.disjointUnion Canon.ExtendedSurface.empty := by
          rw [ExtendedSurface.toOther_sum, ExtendedSurface.toOther_empty]
        refine (hcyl _ _ _).trans ?_
        rw [ht, hv, tensor_castEquiv_right, castEquiv_castEquiv, map_smul, hu]
        refine (map_cylinder_castEquiv F hA rfl _ _
          (Diffeomorph.sumEmpty (𝓡 2) S.toOther.surface.carrier
            (M' := Canon.ExtendedSurface.empty.surface.carrier) ∞)
          (Canon.isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
          (fun a b h => ?_) _).trans ?_
        rotate_left
        · rw [F.map_sumEmpty]
          rfl
        · obtain rfl := eq_of_heq h
          rcases a with a | a
          · exact HEq.rfl
          · exact isEmptyElim a
      map_braiding := fun S S' x y => by
        refine (e _).injective ?_
        refine (hcyl _ _ _).trans ?_
        rw [ht, ht]
        refine (map_cylinder_castEquiv F
          (ExtendedSurface.toOther_sum S S') (ExtendedSurface.toOther_sum S' S) _ _
          (Diffeomorph.sumComm (𝓡 2) S.toOther.surface.carrier ∞ S'.toOther.surface.carrier)
          (Canon.isOrientationPreserving_sumComm _ _ (n := ∞)) (fun a b h => ?_) _).trans ?_
        rotate_left
        · exact congrArg _ (F.map_sumComm _ _ _ _)
        · obtain rfl := eq_of_heq h
          rcases a with a | a <;> exact HEq.rfl
      linkMap := lmap
      linkMap_empty := fun W => rfl
      linkMap_congr := fun W W' L L' ψ hψ hin hout hw hL => by
        show _ ∘ₗ F.map _ ∘ₗ _ = _ ∘ₗ F.map _ ∘ₗ _
        rw [F.map_congr (ExtendedBordismB.toLinked_isEquivalent ψ hψ hin hout hw hL)]
      linkMap_gluing := fun {S S' S''} W₁ L₁ W₂ L₂ X L j₁ j₂ h hL => LinearMap.ext fun v => by
        refine (e S'').injective ?_
        rw [hl, LinearMap.comp_apply, hl, hl,
          ← F.map_congr (h.toLinked_comp_isEquivalent hL), F.map_comp]
        rfl
      linkMap_sum := hsum }
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro S S' W LW E _ M LM X LX j₁ j₂ h hL
    refine (e S').injective ?_
    refine (hl _ _ _).trans ?_
    rw [he, he, hmap]
    exact Canon.bhmvSpace.vector_congr hθ
      (((M.toLinked LM).withEmptySource_comp (W.toLinked LW)).trans
        (h.toLinked_comp_isEquivalent hL).withEmptySource)
  · intro S S' E E' _ _ M L M' L' L'' hL
    refine (e (S.sum S')).injective ?_
    refine (ht _ _).trans ?_
    rw [he, he, he, hjoin, castEquiv_eq_iff, castEquiv_vector]
    have : IsEmpty (E.toOther.disjointUnion E'.toOther).surface.carrier :=
      inferInstanceAs (IsEmpty (E.surface.carrier ⊕ E'.surface.carrier))
    rw [← Canon.LinkedBordism.cast_withEmptySource (ExtendedSurface.toOther_sum E E')
      (ExtendedSurface.toOther_sum S S')]
    exact Canon.bhmvSpace.vector_congr hθ
      (((ExtendedBordismB.toLinked_sum_isEquivalent M M' hL).withEmptySource).trans
        (Canon.LinkedBordism.sum_withEmptySource_isEquivalent_join _ _)).symm
  · intro E _ X L z hz
    show F.unit (castEquiv ExtendedSurface.toOther_empty (e _ (StateSpace.mk p A X L))) = z
    rw [he, castEquiv_vector, hunit,
      hθ (Canon.LinkedBordism.cast_isEquivalent_withEmptyTarget ExtendedSurface.toOther_empty _)]
    exact hvalue E X L z hz

end WRT

end
