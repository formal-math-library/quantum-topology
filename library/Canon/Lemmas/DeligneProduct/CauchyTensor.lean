import Canon.CategoryTheory.Linear.CauchyTensor
import Canon.Lemmas.CategoryTheory.AdditiveDense
import Canon.Lemmas.CategoryTheory.Linear.CauchyCompactProjective
import Canon.TensorCat.DeligneIdempotent

/-!
# The completed tensor product is the Cauchy completion of the linear tensor product

The linear tensor product of two `k`-linear categories `C` and `D` has the pairs of objects as its
objects and the tensor products of the spaces of morphisms as its spaces of morphisms
(`CategoryTheory.LinearTensor`).  Its Cauchy completion is the completed product of `C` and `D` in
the sense of `TensorCat.IsKaroubiDeligneProduct`.

## Main result

* `TensorCat.isKaroubiDeligneProduct_iff_cauchyCompletion`
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents TensorProduct

universe w v u₁ u₂ u₃

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- The functor of pure tensors is a fully faithful linear functor on the linear tensor product. -/
theorem IsKaroubiDeligneProduct.exists_functor (h : IsKaroubiDeligneProduct k T) :
    ∃ (G : LinearTensor k C D ⥤ E) (_ : G.Additive) (_ : G.Linear k) (_ : G.Full) (_ : G.Faithful)
      (α : ∀ c d, G.obj ⟨c, d⟩ ≅ T.obj (c, d)), ∀ {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d'),
        G.map (f ⊗ₜ[k] g : (⟨c, d⟩ : LinearTensor k C D) ⟶ ⟨c', d'⟩) ≫ (α c' d').hom =
          (α c d).hom ≫ T.map (Prod.mkHom f g) := by
  choose e he using h.exists_homEquiv
  let G : LinearTensor k C D ⥤ E :=
    { obj p := T.obj (p.fst, p.snd)
      map {p q} t := e p.fst q.fst p.snd q.snd t
      map_id p := (he _ _ _ _ (𝟙 p.fst) (𝟙 p.snd)).trans (T.map_id _)
      map_comp {p q r} s t := by
        change e _ _ _ _ (LinearTensor.compₗ p q r s t) = _
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s s' hs hs' => simp [hs, hs']
        | tmul f g =>
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add t t' ht ht' => simp [ht, ht']
          | tmul f' g' =>
            have : LinearTensor.compₗ p q r (f ⊗ₜ g) (f' ⊗ₜ g') = (f ≫ f') ⊗ₜ[k] (g ≫ g') := by
              simp [LinearTensor.compₗ]
            rw [this, he, he, he, ← T.map_comp]
            rfl }
  exact ⟨G, ⟨fun {p q s t} => map_add (e p.fst q.fst p.snd q.snd) s t⟩,
    ⟨fun {p q} s r => map_smul (e p.fst q.fst p.snd q.snd) r s⟩,
    ⟨fun {p q} => (e p.fst q.fst p.snd q.snd).surjective⟩,
    ⟨fun {p q _ _} hst => (e p.fst q.fst p.snd q.snd).injective hst⟩, fun c d => Iso.refl _,
    fun f g => (Category.comp_id _).trans ((he _ _ _ _ f g).trans (Category.id_comp _).symm)⟩

/-- **The completed tensor product is the Cauchy completion of the linear tensor product.**  A
functor `T : C × D ⥤ E` exhibits `E` as the completed product of `C` and `D` exactly when a linear
equivalence with `E` from the Cauchy completion of the category of pairs, with the morphism spaces
`Hom(c, c') ⊗ Hom(d, d')`, takes the pair `(c, d)` to `T (c, d)` and `f ⊗ g` to `T (f, g)`. -/
theorem isKaroubiDeligneProduct_iff_cauchyCompletion :
    IsKaroubiDeligneProduct k T ↔ ∃ (F : cauchyCompletion k (LinearTensor k C D) ⥤ E)
      (α : ∀ c d, F.obj ((cauchyCompletion.incl k (LinearTensor k C D)).obj ⟨c, d⟩) ≅ T.obj (c, d)),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
        ∀ {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d'),
          F.map ((cauchyCompletion.incl k (LinearTensor k C D)).map
            (f ⊗ₜ[k] g : (⟨c, d⟩ : LinearTensor k C D) ⟶ ⟨c', d'⟩)) ≫ (α c' d').hom =
              (α c d).hom ≫ T.map (Prod.mkHom f g) := by
  constructor
  · intro h
    obtain ⟨G, _, _, _, _, α, hα⟩ := h.exists_functor
    have : IsCauchyComplete E :=
      { toHasFiniteBiproducts := h.hasFiniteBiproducts
        toIsIdempotentComplete := h.isIdempotentComplete }
    let i := cauchyCompletion.incl k (LinearTensor k C D)
    let F := cauchyCompletion.lift k E G
    let β : i ⋙ F ≅ G := cauchyCompletion.liftIso k E G
    have hsum := cauchyCompletion.exists_sum_comp_eq_id k (LinearTensor k C D)
    have hF : F.Additive := by
      have : ((functorExtension₂ _ _).obj (cauchyCompletion.matLift E G)).Additive :=
        ⟨fun {_ _ f g} => Karoubi.hom_ext _ _
          ((cauchyCompletion.matLift E G).map_add (f := f.f) (g := g.f))⟩
      exact inferInstanceAs ((functorExtension₂ _ _).obj (cauchyCompletion.matLift E G) ⋙
        (toKaroubiEquivalence E).inverse).Additive
    have : (i ⋙ F).Full := .of_iso β.symm
    have : (i ⋙ F).Faithful := .of_iso β.symm
    have : F.Full := Functor.full_of_sum_comp_eq_id i F hsum
    have : F.Faithful := Functor.faithful_of_sum_comp_eq_id i F hsum
    have : F.EssSurj := ⟨fun Z => by
      obtain ⟨n, X, Y, a, b, hab⟩ := h.exists_retract Z
      refine Functor.essImage_of_sum_comp_eq_id F (A := fun j => i.obj ⟨X j, Y j⟩)
        (a := fun j => a j ≫ (β.app ⟨X j, Y j⟩ ≪≫ α _ _).inv)
        (b := fun j => (β.app ⟨X j, Y j⟩ ≪≫ α _ _).hom ≫ b j) ?_
      simpa using hab⟩
    have hE : F.IsEquivalence := { }
    have hL : F.Linear k := ⟨fun f r => by
      refine Functor.map_smul_of_sum_comp_eq_id i hsum (fun r X => ?_) f r
      have hn := β.hom.naturality (r • 𝟙 X)
      rw [Functor.comp_map, G.map_smul, G.map_id, i.map_smul, i.map_id, Linear.comp_smul,
        Category.comp_id] at hn
      rw [← cancel_mono (β.hom.app X), hn, Linear.smul_comp, Category.id_comp]⟩
    refine ⟨F, fun c d => β.app ⟨c, d⟩ ≪≫ α c d, hE, hF, hL, fun {c c' d d'} f g => ?_⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (α c' d').hom)
      (β.hom.naturality (X := ⟨c, d⟩) (Y := ⟨c', d'⟩) (f ⊗ₜ[k] g))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (β.hom.app ⟨c, d⟩ ≫ ·) (hα f g)).trans
      (Category.assoc _ _ _).symm)
  · rintro ⟨F, α, _, _, _, hα⟩
    let i := cauchyCompletion.incl k (LinearTensor k C D)
    have : HasFiniteProducts E :=
      ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence F.inv⟩
    refine ⟨.of_hasFiniteProducts,
      (isIdempotentComplete_iff_of_equivalence F.asEquivalence).1 inferInstance,
      fun c c' d d' => ?_, fun Z => ?_⟩
    · let e₁ : ((c ⟶ c') ⊗[k] (d ⟶ d')) ≃ₗ[k] (i.obj ⟨c, d⟩ ⟶ i.obj ⟨c', d'⟩) :=
        .ofBijective (i.mapLinearMap k (X := ⟨c, d⟩) (Y := ⟨c', d'⟩))
          ⟨i.map_injective, i.map_surjective⟩
      let e₂ : (i.obj ⟨c, d⟩ ⟶ i.obj ⟨c', d'⟩) ≃ₗ[k] _ :=
        .ofBijective (F.mapLinearMap k (X := i.obj ⟨c, d⟩) (Y := i.obj ⟨c', d'⟩))
          ⟨F.map_injective, F.map_surjective⟩
      exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ Linear.homCongr k (α c d) (α c' d'), fun f g =>
        (Category.assoc _ _ _).trans ((congrArg ((α c d).inv ≫ ·) (hα f g)).trans
          ((α c d).inv_hom_id_assoc _))⟩
    · let P := F.objPreimage Z
      let φ : F.obj P ≅ Z := F.objObjPreimageIso Z
      obtain ⟨J, _, X, a, b, hab⟩ :=
        cauchyCompletion.exists_sum_comp_eq_id k (LinearTensor k C D) P
      let q := (Fintype.equivFin J).symm
      let β (j : J) : F.obj (i.obj (X j)) ≅ T.obj ((X j).fst, (X j).snd) := α _ _
      refine ⟨_, fun j => (X (q j)).fst, fun j => (X (q j)).snd,
        fun j => φ.inv ≫ F.map (a (q j)) ≫ (β (q j)).hom,
        fun j => (β (q j)).inv ≫ F.map (b (q j)) ≫ φ.hom, ?_⟩
      rw [q.sum_comp fun j => (φ.inv ≫ F.map (a j) ≫ (β j).hom) ≫
        (β j).inv ≫ F.map (b j) ≫ φ.hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      simp only [← Preadditive.comp_sum, ← F.map_comp_assoc, ← Preadditive.sum_comp, ← F.map_sum,
        hab, F.map_id, Category.id_comp, φ.inv_hom_id]

end TensorCat
