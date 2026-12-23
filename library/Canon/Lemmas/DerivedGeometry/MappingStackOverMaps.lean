import Canon.DerivedGeometry.RelativeMappingStack
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath

/-!
# Maps to a mapping stack over a base

A map from a prestack `T` to the mapping stack over `S` out of a space `K` is a map `K × T ⟶ X`
with a map `T ⟶ S` and a path from the composite with `X ⟶ S` to the family constant in `K`.

## Main results

* `DerivedGeometry.Prestack.mappingStackOver.exists_homEquiv`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack.mappingStackOver

variable {k : Type u} [CommRing k] {X S : Prestack k} (K : SSet.{u + 1}) (π : X ⟶ S)

/-- The family of a map of mapping stacks is the composite of the families. -/
theorem whiskerLeft_map_ev :
    K ◁ (mappingStack.map K π).hom.left ≫ fibrewisePower.ev K S.obj =
      fibrewisePower.ev K X.obj ≫ π.hom.left :=
  fibrewisePower.lift_ev _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w π.hom)).trans
    (fibrewisePower.ev_hom K X.obj)))

/-- The family of a constant map is constant. -/
theorem whiskerLeft_const_ev :
    K ◁ (mappingStack.const K S).hom.left ≫ fibrewisePower.ev K S.obj = snd _ _ :=
  fibrewisePower.lift_ev _ rfl

/-- Maps to a mapping stack over the algebras are determined by their families. -/
theorem hom_ext_ev {Z : SSet.{u + 1}} {a b : Z ⟶ (mappingStack K X).points}
    (h : a ≫ (mappingStack K X).proj = b ≫ (mappingStack K X).proj)
    (h' : K ◁ a ≫ fibrewisePower.ev K X.obj = K ◁ b ≫ fibrewisePower.ev K X.obj) : a = b :=
  congrArg CommaMorphism.left (fibrewisePower.hom_ext
    (f := (Over.homMk a : Over.mk (a ≫ (mappingStack K X).proj) ⟶ fibrewisePower K X.obj))
    (g := Over.homMk b h.symm) h')

/-- **The universal property of the mapping stack over a base.** The maps from `T` to the mapping
stack over `S` are the triples of a map `K × T ⟶ X`, a map `T ⟶ S` and a path between their
images in `S`, all over the algebras; the map `T ⟶ S` is the composite with the structure map. -/
theorem exists_homEquiv (T : Prestack k) :
    ∃ e : (T ⟶ mappingStackOver K π) ≃
        {p : (K ⊗ T.points ⟶ X.points) × (T ⟶ S) × (K ⊗ (T.points ⊗ Δ[1]) ⟶ S.points) //
          p.1 ≫ X.proj = snd _ _ ≫ T.proj ∧ p.2.2 ≫ S.proj = snd _ _ ≫ fst _ _ ≫ T.proj ∧
            K ◁ ι₀ ≫ p.2.2 = p.1 ≫ π.hom.left ∧ K ◁ ι₁ ≫ p.2.2 = snd _ _ ≫ p.2.1.hom.left},
      ∀ z, (e z).1.1 = K ◁ (z ≫ fibreProduct.fst _ _).hom.left ≫ fibrewisePower.ev K X.obj ∧
        (e z).1.2.1 = z ≫ proj K π := by
  let f := (mappingStack.map K π).hom
  let g := (mappingStack.const K S).hom
  -- the family of a map over the algebras lies over the algebras
  have hev : ∀ {Y : Prestack k} {Z : SSet.{u + 1}} (a : Z ⟶ (mappingStack K Y).points),
      (K ◁ a ≫ fibrewisePower.ev K Y.obj) ≫ Y.proj = snd _ _ ≫ a ≫ (mappingStack K Y).proj :=
    fun a => (Category.assoc _ _ _).trans ((congrArg (K ◁ a ≫ ·)
      (fibrewisePower.ev_hom K _)).trans (whiskerLeft_snd_assoc _ _ _))
  have hc : ∀ {Y : Prestack k} {A B : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ (mappingStack K Y).points),
      K ◁ a ≫ K ◁ b ≫ fibrewisePower.ev K Y.obj = K ◁ (a ≫ b) ≫ fibrewisePower.ev K Y.obj :=
    fun a b => (whiskerLeft_comp_assoc _ _ _ _).symm
  let H : (T ⟶ mappingStackOver K π) → (T.points ⊗ Δ[1] ⟶ (mappingStack K S).points) :=
    fun z => z.hom.left ▷ Δ[1] ≫ pathFibreProduct.homotopy f g
  have hH : ∀ z, H z ≫ (mappingStack K S).proj = fst _ _ ≫ T.proj := fun z =>
    (Category.assoc _ _ _).trans ((congrArg (z.hom.left ▷ Δ[1] ≫ ·)
      (pathFibreProduct.homotopy_hom f g)).trans ((whiskerRight_fst_assoc _ _ _).trans
        (congrArg (fst _ _ ≫ ·) (Over.w z.hom))))
  have hH₀ : ∀ z, ι₀ ≫ H z = (z ≫ fibreProduct.fst _ _).hom.left ≫ f.left := fun z =>
    (ι₀_comp_assoc _ _).trans ((congrArg (z.hom.left ≫ ·)
      (pathFibreProduct.ι₀_homotopy f g)).trans (Category.assoc _ _ _).symm)
  have hH₁ : ∀ z, ι₁ ≫ H z = (z ≫ proj K π).hom.left ≫ g.left := fun z =>
    (ι₁_comp_assoc _ _).trans ((congrArg (z.hom.left ≫ ·)
      (pathFibreProduct.ι₁_homotopy f g)).trans (Category.assoc _ _ _).symm)
  let F : (T ⟶ mappingStackOver K π) →
      {p : (K ⊗ T.points ⟶ X.points) × (T ⟶ S) × (K ⊗ (T.points ⊗ Δ[1]) ⟶ S.points) //
          p.1 ≫ X.proj = snd _ _ ≫ T.proj ∧ p.2.2 ≫ S.proj = snd _ _ ≫ fst _ _ ≫ T.proj ∧
            K ◁ ι₀ ≫ p.2.2 = p.1 ≫ π.hom.left ∧ K ◁ ι₁ ≫ p.2.2 = snd _ _ ≫ p.2.1.hom.left} :=
    fun z => ⟨(K ◁ (z ≫ fibreProduct.fst _ _).hom.left ≫ fibrewisePower.ev K X.obj, z ≫ proj K π,
      K ◁ H z ≫ fibrewisePower.ev K S.obj),
      (hev _).trans (congrArg (snd _ _ ≫ ·) (Over.w (z ≫ fibreProduct.fst _ _).hom)),
      (hev _).trans (congrArg (snd _ _ ≫ ·) (hH z)),
      (hc _ _).trans ((congrArg (K ◁ · ≫ _) (hH₀ z)).trans ((hc _ _).symm.trans
        ((congrArg (_ ≫ ·) (whiskerLeft_map_ev K π)).trans (Category.assoc _ _ _).symm))),
      (hc _ _).trans ((congrArg (K ◁ · ≫ _) (hH₁ z)).trans ((hc _ _).symm.trans
        ((congrArg (_ ≫ ·) (whiskerLeft_const_ev K)).trans (whiskerLeft_snd _ _))))⟩
  refine ⟨Equiv.ofBijective F ⟨fun z z' h => ?_, fun ⟨⟨Φ, s, G⟩, h₁, h₂, h₃, h₄⟩ => ?_⟩,
    fun z => ⟨rfl, rfl⟩⟩
  · have h₁ := congrArg (fun p => p.1.1) h
    have h₂ : z ≫ proj K π = z' ≫ proj K π := congrArg (fun p => p.1.2.1) h
    have h₃ := congrArg (fun p => p.1.2.2) h
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pathFibreProduct.hom_ext
      (hom_ext_ev K ?_ h₁) (congrArg (fun a => a.hom.left) h₂)
      (hom_ext_ev K ((hH z).trans (hH z').symm) h₃)))
    exact (Over.w (z ≫ fibreProduct.fst _ _).hom).trans
      (Over.w (z' ≫ fibreProduct.fst _ _).hom).symm
  · let x : T.obj ⟶ fibrewisePower K X.obj := fibrewisePower.lift Φ h₁
    let G' : Over.mk (fst T.points Δ[1] ≫ T.proj) ⟶ fibrewisePower K S.obj :=
      fibrewisePower.lift G h₂
    have hx : K ◁ x.left ≫ fibrewisePower.ev K X.obj = Φ := fibrewisePower.lift_ev Φ h₁
    have hG : K ◁ G'.left ≫ fibrewisePower.ev K S.obj = G :=
      fibrewisePower.lift_ev (T := Over.mk (fst T.points Δ[1] ≫ T.proj)) G h₂
    have e₀ : ι₀ ≫ G'.left = x.left ≫ f.left :=
      hom_ext_ev K ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (Over.w G')).trans
        ((ι₀_fst_assoc _ _).trans (Over.w (x ≫ f)).symm)))
        ((hc ι₀ G'.left).symm.trans ((congrArg (K ◁ ι₀ ≫ ·) hG).trans (h₃.trans
          ((congrArg (· ≫ π.hom.left) hx.symm).trans ((Category.assoc _ _ _).trans
            ((congrArg (K ◁ x.left ≫ ·) (whiskerLeft_map_ev K π).symm).trans
              (hc x.left f.left)))))))
    have e₁ : ι₁ ≫ G'.left = s.hom.left ≫ g.left :=
      hom_ext_ev K ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (Over.w G')).trans
        ((ι₁_fst_assoc _ _).trans (Over.w (s.hom ≫ g)).symm)))
        ((hc ι₁ G'.left).symm.trans ((congrArg (K ◁ ι₁ ≫ ·) hG).trans (h₄.trans
          ((whiskerLeft_snd K s.hom.left).symm.trans
            ((congrArg (K ◁ s.hom.left ≫ ·) (whiskerLeft_const_ev K).symm).trans
              (hc s.hom.left g.left))))))
    refine ⟨ObjectProperty.homMk (pathFibreProduct.ofPath x s.hom G'.left (Over.w G') e₀ e₁),
      Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · exact (congrArg (fun a => K ◁ a ≫ _) (congrArg CommaMorphism.left
        (pathFibreProduct.ofPath_fst x s.hom G'.left (Over.w G') e₀ e₁))).trans hx
    · exact ObjectProperty.hom_ext _
        (pathFibreProduct.ofPath_snd x s.hom G'.left (Over.w G') e₀ e₁)
    · exact (congrArg (fun a => K ◁ a ≫ _)
        (pathFibreProduct.ofPath_homotopy x s.hom G'.left (Over.w G') e₀ e₁)).trans hG

end DerivedGeometry.Prestack.mappingStackOver
