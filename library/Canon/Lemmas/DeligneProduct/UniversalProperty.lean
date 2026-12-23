import Canon.Lemmas.DeligneProduct.CauchyTensor
import Canon.Lemmas.DeligneProduct.SumExtension
import Canon.Lemmas.TensorCat.RetractExtension

/-!
# The universal property of the completed tensor product

Let `T : C × D ⥤ E` be a bilinear functor of `k`-linear categories, where `E` has finite direct sums
and its idempotents split.  Then `E` is the completed tensor product of `C` and `D` in the sense of
`TensorCat.IsKaroubiDeligneProduct` exactly when, for all `k`-linear categories `A` of this kind,
composition with `T` is an equivalence from the linear functors on `E` to the bilinear functors on
`C × D`.

## Main definitions

* `TensorCat.CompletedProduct.LinearFunctor k E A`: the category of linear functors.
* `TensorCat.CompletedProduct.BilinearFunctor k C D A`: the category of bilinear functors.
* `TensorCat.CompletedProduct.restriction`: composition with a bilinear functor.

## Main results

* `TensorCat.CompletedProduct.isEquivalence_restriction`: the universal property.
* `TensorCat.CompletedProduct.isKaroubiDeligneProduct_iff`: it characterises the completed product.
-/

noncomputable section

namespace TensorCat.CompletedProduct

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v v' u₁ u₂ u₃ u₄

variable (k : Type w) [Field k]

/-- The category of linear functors from `E` to `A`. -/
abbrev LinearFunctor (E : Type u₃) [Category.{v} E] [Preadditive E] [Linear k E] (A : Type u₄)
    [Category.{v'} A] [Preadditive A] [Linear k A] :=
  ObjectProperty.FullSubcategory fun F : E ⥤ A => F.Additive ∧ F.Linear k

/-- The category of functors from `C × D` to `A` that are linear in both variables. -/
abbrev BilinearFunctor (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] (D : Type u₂)
    [Category.{v} D] [Preadditive D] [Linear k D] (A : Type u₄) [Category.{v'} A] [Preadditive A]
    [Linear k A] :=
  ObjectProperty.FullSubcategory fun B : C × D ⥤ A => IsBilinearCurried k (Functor.curry.obj B)

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- Composition with a bilinear functor `T`, from linear functors to bilinear functors. -/
def restriction (T : C × D ⥤ E) [IsBilinearCurried k (Functor.curry.obj T)] (A : Type u₄)
    [Category.{v'} A] [Preadditive A] [Linear k A] :
    LinearFunctor k E A ⥤ BilinearFunctor k C D A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ A).obj T) fun F => by
    have := F.2.1
    have := F.2.2
    exact
    { add_left f f' y := (congrArg F.1.map (IsBilinearCurried.add_left (k := k)
          (B := Functor.curry.obj T) f f' y)).trans F.1.map_add
      smul_left a f y := (congrArg F.1.map (IsBilinearCurried.smul_left
          (B := Functor.curry.obj T) a f y)).trans (F.1.map_smul a _)
      add_right x _ _ g g' := (congrArg F.1.map (IsBilinearCurried.add_right (k := k)
          (B := Functor.curry.obj T) x g g')).trans F.1.map_add
      smul_right x _ _ a g := (congrArg F.1.map (IsBilinearCurried.smul_right
          (B := Functor.curry.obj T) x a g)).trans (F.1.map_smul a _) }

variable {k}

/-- A linear functor extends to the Cauchy completion. -/
theorem exists_linear_lift {A : Type u₄} [Category.{v'} A] [Preadditive A] [Linear k A]
    [IsCauchyComplete A] (G : C ⥤ A) [G.Additive] [G.Linear k] :
    ∃ F : cauchyCompletion k C ⥤ A, F.Additive ∧ F.Linear k ∧
      Nonempty (cauchyCompletion.incl k C ⋙ F ≅ G) := by
  let i := cauchyCompletion.incl k C
  let F := cauchyCompletion.lift k A G
  let β : i ⋙ F ≅ G := cauchyCompletion.liftIso k A G
  have hF : F.Additive := by
    have : ((Idempotents.functorExtension₂ _ _).obj (cauchyCompletion.matLift A G)).Additive :=
      ⟨fun {_ _ f g} => Idempotents.Karoubi.hom_ext _ _
        ((cauchyCompletion.matLift A G).map_add (f := f.f) (g := g.f))⟩
    exact inferInstanceAs
      ((Idempotents.functorExtension₂ _ _).obj (cauchyCompletion.matLift A G) ⋙
        (Idempotents.toKaroubiEquivalence A).inverse).Additive
  refine ⟨F, hF, ⟨fun f r => ?_⟩, ⟨β⟩⟩
  refine Functor.map_smul_of_sum_comp_eq_id i (cauchyCompletion.exists_sum_comp_eq_id k C)
    (fun r X => ?_) f r
  have hn := β.hom.naturality (r • 𝟙 X)
  rw [Functor.comp_map, G.map_smul, G.map_id, i.map_smul, i.map_id, Linear.comp_smul,
    Category.comp_id] at hn
  rw [← cancel_mono (β.hom.app X), hn, Linear.smul_comp, Category.id_comp]

/-- The functor of pairs to the linear tensor product. -/
def pairFunctor : C × D ⥤ LinearTensor k C D where
  obj p := ⟨p.1, p.2⟩
  map f := f.1 ⊗ₜ f.2
  map_id _ := rfl
  map_comp {p q r} f g := by
    show _ = LinearTensor.compₗ (⟨p.1, p.2⟩ : LinearTensor k C D) ⟨q.1, q.2⟩ ⟨r.1, r.2⟩ _ _
    simp [LinearTensor.compₗ]

/-- A bilinear functor is a linear functor on the linear tensor product. -/
theorem exists_pairFunctor_comp_iso {A : Type u₄} [Category.{v'} A] [Preadditive A] [Linear k A]
    (B : C × D ⥤ A) [IsBilinearCurried k (Functor.curry.obj B)] :
    ∃ G : LinearTensor k C D ⥤ A, G.Additive ∧ G.Linear k ∧ Nonempty (pairFunctor ⋙ G ≅ B) := by
  let b (p q : LinearTensor k C D) := IsBilinearCurried.mapBilin (k := k) (Functor.curry.obj B)
    p.fst q.fst p.snd q.snd
  have hb : ∀ (p q : LinearTensor k C D) (f : p.fst ⟶ q.fst) (g : p.snd ⟶ q.snd),
      b p q f g = B.map (Prod.mkHom f g) := fun p q f g => by
    show B.map (Prod.mkHom f (𝟙 _)) ≫ B.map (Prod.mkHom (𝟙 _) g) = _
    rw [← B.map_comp]
    exact congrArg B.map (Prod.ext (Category.comp_id f) (Category.id_comp g))
  let G : LinearTensor k C D ⥤ A :=
    { obj p := B.obj (p.fst, p.snd)
      map {p q} t := TensorProduct.lift (b p q) t
      map_id p := (hb p p (𝟙 _) (𝟙 _)).trans (B.map_id _)
      map_comp {p q r} s t := by
        change TensorProduct.lift (b p r) (LinearTensor.compₗ p q r s t) = _
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', Preadditive.add_comp]
        | tmul f g =>
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add t t' ht ht' => simp only [map_add, ht, ht', Preadditive.comp_add]
          | tmul f' g' =>
            have : LinearTensor.compₗ p q r (f ⊗ₜ g) (f' ⊗ₜ g') = (f ≫ f') ⊗ₜ[k] (g ≫ g') := by
              simp [LinearTensor.compₗ]
            rw [this, TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hb,
              hb, hb, ← B.map_comp]
            rfl }
  refine ⟨G, ⟨fun {p q s t} => map_add (TensorProduct.lift (b p q)) s t⟩,
    ⟨fun {p q} t r => map_smul (TensorProduct.lift (b p q)) r t⟩,
    ⟨NatIso.ofComponents (fun p => Iso.refl _) fun {p q} f => ?_⟩⟩
  exact (Category.comp_id _).trans ((hb ⟨p.1, p.2⟩ ⟨q.1, q.2⟩ f.1 f.2).trans
    (Category.id_comp _).symm)

/-- **The universal property.**  For a `k`-linear category `A` with finite direct sums and split
idempotents, composition with the functor of pure tensors is an equivalence from the linear functors
on the completed product of `C` and `D` to the bilinear functors on `C × D`. -/
theorem isEquivalence_restriction {T : C × D ⥤ E}
    (h : IsKaroubiDeligneProduct k T) [IsBilinearCurried k (Functor.curry.obj T)] (A : Type u₄)
    [Category.{v'} A] [Preadditive A] [Linear k A] [HasFiniteBiproducts A]
    [IsIdempotentComplete A] : (restriction k T A).IsEquivalence := by
  have hA : IsCauchyComplete A := { }
  have hbij : ∀ F G : LinearFunctor k E A,
      Function.Bijective fun α : F.obj ⟶ G.obj => Functor.whiskerLeft T α := fun F G => by
    have := F.2.1
    have := F.2.2
    have := G.2.1
    have := G.2.2
    refine bijective_whiskerLeft_of_retract T F.obj G.obj (fun Z => ?_) fun τ a b φ => ?_
    · obtain ⟨n, X, Y, into, back, hsum⟩ := h.exists_retract Z
      exact ⟨n, fun i => (X i, Y i), into, back, hsum⟩
    · obtain ⟨e, he⟩ := h.exists_homEquiv a.1 b.1 a.2 b.2
      obtain ⟨t, rfl⟩ := e.surjective φ
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g => rw [he]; exact τ.naturality (Prod.mkHom f g)
      | add s t hs ht => simp only [map_add, Functor.map_add, Preadditive.add_comp,
          Preadditive.comp_add, hs, ht]
  have : (restriction k T A).Full := ⟨fun {F G} β => by
    obtain ⟨α, hα⟩ := (hbij F G).2 β.hom
    exact ⟨ObjectProperty.homMk α, ObjectProperty.hom_ext _ hα⟩⟩
  have : (restriction k T A).Faithful := ⟨fun {F G α β} h => by
    have h' : ((restriction k T A).map α).hom = ((restriction k T A).map β).hom := by rw [h]
    exact ObjectProperty.hom_ext _ ((hbij F G).1 h')⟩
  have : (restriction k T A).EssSurj := ⟨fun B => by
    have := B.2
    obtain ⟨G, _, _, ⟨γ⟩⟩ := exists_pairFunctor_comp_iso (k := k) B.obj
    obtain ⟨L, _, _, ⟨δ⟩⟩ := exists_linear_lift (k := k) G
    obtain ⟨F, α, _, hF, hF', hα⟩ := isKaroubiDeligneProduct_iff_cauchyCompletion.1 h
    let i := cauchyCompletion.incl k (LinearTensor k C D)
    let ε : pairFunctor ⋙ i ⋙ F ≅ T := NatIso.ofComponents (fun p => α p.1 p.2) fun f => hα f.1 f.2
    have : F.asEquivalence.functor.Additive := hF
    have : F.asEquivalence.functor.Linear k := hF'
    have : F.inv.Additive := F.asEquivalence.inverse_additive
    have : F.inv.Linear k := F.asEquivalence.inverseLinear k
    refine ⟨⟨F.inv ⋙ L, inferInstance, inferInstance⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact Functor.isoWhiskerRight ε.symm (F.inv ⋙ L) ≪≫
      Functor.isoWhiskerLeft (pairFunctor ⋙ i)
        (Functor.isoWhiskerRight F.asEquivalence.unitIso.symm L) ≪≫
      Functor.isoWhiskerLeft pairFunctor δ ≪≫ γ⟩
  exact { }

instance : IsBilinearCurried k (Functor.curry.obj (pairFunctor (k := k) (C := C) (D := D))) where
  add_left {x x'} f f' y := TensorProduct.add_tmul (M := x ⟶ x') (N := y ⟶ y) f f' _
  smul_left {x x'} a f y := (TensorProduct.smul_tmul' (M := x ⟶ x') (N := y ⟶ y) a f _).symm
  add_right x {y y'} g g' := TensorProduct.tmul_add (M := x ⟶ x) (N := y ⟶ y') _ g g'
  smul_right x {y y'} a g := TensorProduct.tmul_smul (M := x ⟶ x) (N := y ⟶ y') a _ g

/-- **The completed product by its universal property.**  A bilinear functor to a `k`-linear
category with finite direct sums and split idempotents is the functor of pure tensors of a completed
product exactly when composition with it is an equivalence from linear to bilinear functors, for all
targets of this kind. -/
theorem isKaroubiDeligneProduct_iff {E : Type (max 1 u₁ u₂ v)}
    [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [IsIdempotentComplete E]
    (T : C × D ⥤ E) [IsBilinearCurried k (Functor.curry.obj T)] :
    IsKaroubiDeligneProduct k T ↔ ∀ (A : Type (max 1 u₁ u₂ v)) [Category.{v} A] [Preadditive A]
      [Linear k A] [HasFiniteBiproducts A] [IsIdempotentComplete A],
      (restriction k T A).IsEquivalence := by
  refine ⟨fun h A _ _ _ _ _ => isEquivalence_restriction h A, fun h => ?_⟩
  let K := cauchyCompletion k (LinearTensor k C D)
  let i : LinearFunctor k (LinearTensor k C D) K :=
    ⟨cauchyCompletion.incl k (LinearTensor k C D), inferInstance, inferInstance⟩
  let T₀ : BilinearFunctor k C D K := (restriction k pairFunctor K).obj i
  have : IsBilinearCurried k (Functor.curry.obj T₀.obj) := T₀.2
  have h₀ : IsKaroubiDeligneProduct k T₀.obj := isKaroubiDeligneProduct_iff_cauchyCompletion.2
    ⟨𝟭 K, fun c d => Iso.refl _, inferInstance, inferInstance, inferInstance, fun f g =>
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
  have := h K
  have := h E
  have := isEquivalence_restriction h₀ K
  have := isEquivalence_restriction h₀ E
  let T' : BilinearFunctor k C D E := ⟨T, inferInstance⟩
  let F := (restriction k T K).objPreimage T₀
  let G := (restriction k T₀.obj E).objPreimage T'
  let α : T ⋙ F.obj ≅ T₀.obj :=
    (ObjectProperty.ι _).mapIso ((restriction k T K).objObjPreimageIso T₀)
  let β : T₀.obj ⋙ G.obj ≅ T :=
    (ObjectProperty.ι _).mapIso ((restriction k T₀.obj E).objObjPreimageIso T')
  have := F.2.1
  have := F.2.2
  have := G.2.1
  have := G.2.2
  let FG : LinearFunctor k E E := ⟨F.obj ⋙ G.obj, inferInstance, inferInstance⟩
  let GF : LinearFunctor k K K := ⟨G.obj ⋙ F.obj, inferInstance, inferInstance⟩
  let η : FG ≅ ⟨𝟭 E, inferInstance, inferInstance⟩ := (restriction k T E).preimageIso
    (ObjectProperty.isoMk _ (Functor.isoWhiskerRight α G.obj ≪≫ β))
  let ε : GF ≅ ⟨𝟭 K, inferInstance, inferInstance⟩ := (restriction k T₀.obj K).preimageIso
    (ObjectProperty.isoMk _ (Functor.isoWhiskerRight β F.obj ≪≫ α))
  let e : K ≌ E := CategoryTheory.Equivalence.mk G.obj F.obj ((ObjectProperty.ι _).mapIso ε).symm
    ((ObjectProperty.ι _).mapIso η)
  exact isKaroubiDeligneProduct_iff_cauchyCompletion.2 ⟨G.obj, fun c d => β.app (c, d),
    e.isEquivalence_functor, inferInstance, inferInstance, fun f g =>
      β.hom.naturality (Prod.mkHom f g)⟩

end TensorCat.CompletedProduct
