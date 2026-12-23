/-
The completion by direct sums is the Deligne tensor product of semisimple categories.
-/
import Canon.Lemmas.DeligneProduct.SumSemisimple
import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreProduct
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.Lemmas.TensorCat.WittRelation.ProductExtension

/-!
# Deligne products of semisimple categories

* `TensorCat.IsDeligneProduct.isDeligneTensorProduct`: between semisimple locally finite
  categories a completion under direct sums has the universal property of the Deligne tensor
  product.
* `TensorCat.IsDeligneTensorProduct.isDeligneProduct`: for fusion categories over an
  algebraically closed field, conversely.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- A Deligne product functor is linear in each variable. -/
theorem IsDeligneProduct.isBilinearCurried (h : IsDeligneProduct k T) :
    IsBilinearCurried k (Functor.curry.obj T) where
  add_left {x x'} f f' y := by
    obtain ⟨e, he⟩ := h.exists_homEquiv x x' y y
    change T.map (Prod.mkHom (f + f') (𝟙 y)) =
      T.map (Prod.mkHom f (𝟙 y)) + T.map (Prod.mkHom f' (𝟙 y))
    rw [← he, ← he, ← he, TensorProduct.add_tmul, map_add]
  smul_left {x x'} a f y := by
    obtain ⟨e, he⟩ := h.exists_homEquiv x x' y y
    change T.map (Prod.mkHom (a • f) (𝟙 y)) = a • T.map (Prod.mkHom f (𝟙 y))
    rw [← he, ← he, ← TensorProduct.smul_tmul', map_smul]
  add_right x {y y'} g g' := by
    obtain ⟨e, he⟩ := h.exists_homEquiv x x y y'
    change T.map (Prod.mkHom (𝟙 x) (g + g')) =
      T.map (Prod.mkHom (𝟙 x) g) + T.map (Prod.mkHom (𝟙 x) g')
    rw [← he, ← he, ← he, TensorProduct.tmul_add, map_add]
  smul_right x {y y'} a g := by
    obtain ⟨e, he⟩ := h.exists_homEquiv x x y y'
    change T.map (Prod.mkHom (𝟙 x) (a • g)) = a • T.map (Prod.mkHom (𝟙 x) g)
    rw [← he, ← he, TensorProduct.tmul_smul, map_smul]

/-- A bilinear functor of two variables out of semisimple locally finite categories to an
abelian category is right exact bilinear. -/
theorem isRightExactBilinear_of_isSemisimple [IsLocallyFinite k C] [IsSemisimple C]
    [IsLocallyFinite k D] [IsSemisimple D] (hE : ∃ a : Abelian E, a.toPreadditive = ‹Preadditive E›)
    (B : C ⥤ D ⥤ E) [IsBilinearCurried k B] : IsRightExactBilinear k B := by
  obtain ⟨a, ha⟩ := hE
  subst ha
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have := IsBilinearCurried.additive_obj (k := k) B x
    have := IsBilinearCurried.linear_obj (k := k) B x
    exact ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isSemisimple k _⟩
  · have := IsBilinearCurried.additive_obj (k := k) B.flip y
    have := IsBilinearCurried.linear_obj (k := k) B.flip y
    exact ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isSemisimple k _⟩

/-- **Semisimple Deligne products.** A completion under finite direct sums of semisimple locally
finite categories, semisimple and locally finite itself, is their Deligne tensor product. -/
theorem IsDeligneProduct.isDeligneTensorProduct [IsLocallyFinite k C] [IsSemisimple C]
    [IsLocallyFinite k D] [IsSemisimple D] [IsLocallyFinite k E] [IsSemisimple E]
    (h : IsDeligneProduct k T) : IsDeligneTensorProduct k (Functor.curry.obj T) := by
  have := h.isBilinearCurried
  refine ⟨isRightExactBilinear_of_isSemisimple (IsLocallyFinite.abelian (k := k)) (Functor.curry.obj T),
    (IsLocallyFinite.abelian (k := k)), fun L _ _ _ => ?_⟩
  let Φ := postcompBilinear k L (Functor.curry.obj T)
    (isRightExactBilinear_of_isSemisimple (IsLocallyFinite.abelian (k := k)) (Functor.curry.obj T))
  have hfaith : Φ.Faithful := ⟨fun {G G'} α β hαβ => by
    have := G.property.1
    apply ObjectProperty.hom_ext
    exact IsDeligneProduct.app_ext (k := k) G.obj G'.obj h fun p =>
      congrArg (fun t => (t.hom.app p.1).app p.2) hαβ⟩
  have hfull : Φ.Full := ⟨fun {G G'} τ => by
    have := G.property.1
    have := G'.property.1
    let θ : ∀ p : C × D, G.obj.obj (T.obj p) ⟶ G'.obj.obj (T.obj p) :=
      fun p => (τ.hom.app p.1).app p.2
    have hθ : ∀ {p q : C × D} (f : p ⟶ q),
        G.obj.map (T.map f) ≫ θ q = θ p ≫ G'.obj.map (T.map f) := fun {p q} f => by
      have h1 := congrArg (fun t => t.app p.2) (τ.hom.naturality f.1)
      have h2 := (τ.hom.app q.1).naturality f.2
      change G.obj.map (T.map (Prod.mkHom f.1 (𝟙 p.2))) ≫ θ (q.1, p.2) =
        θ p ≫ G'.obj.map (T.map (Prod.mkHom f.1 (𝟙 p.2))) at h1
      change G.obj.map (T.map (Prod.mkHom (𝟙 q.1) f.2)) ≫ θ q =
        θ (q.1, p.2) ≫ G'.obj.map (T.map (Prod.mkHom (𝟙 q.1) f.2)) at h2
      have e : f = (show p ⟶ (q.1, p.2) from Prod.mkHom f.1 (𝟙 p.2)) ≫
          (show (q.1, p.2) ⟶ q from Prod.mkHom (𝟙 q.1) f.2) :=
        Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
      rw [e, T.map_comp, G.obj.map_comp, G'.obj.map_comp, Category.assoc, h2,
        reassoc_of% h1]
    refine ⟨⟨IsDeligneProduct.extend (k := k) G.obj G'.obj θ h hθ⟩, ?_⟩
    refine ObjectProperty.hom_ext (h := NatTrans.ext (funext fun x => NatTrans.ext (funext fun y => ?_)))
    exact IsDeligneProduct.extend_app_obj (k := k) G.obj G'.obj θ h hθ (x, y)⟩
  have hess : Φ.EssSurj := ⟨fun B => by
    obtain ⟨hB₁, hB₂⟩ := B.property
    have : IsBilinearCurried k B.obj :=
      { add_left := fun {x x'} f f' y => (hB₂ y).1.map_add
        smul_left := fun {x x'} a f y => by
          have := (hB₂ y).2.1
          exact (B.obj.flip.obj y).map_smul a f
        add_right := fun x {y y'} g g' => (hB₁ x).1.map_add
        smul_right := fun x {y y'} a g => by
          have := (hB₁ x).2.1
          exact (B.obj.obj x).map_smul a g }
    have : HasFiniteBiproducts L := Abelian.hasFiniteBiproducts
    obtain ⟨G, _, _, _, ⟨i⟩⟩ :=
      h.exists_functor_isEquivalence (DeligneSum.isDeligneProduct_box k C D)
    let H : E ⥤ L := G ⋙ DeligneSum.extend (k := k) B.obj
    have hH : IsRightExactLinear k H :=
      ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isSemisimple k H⟩
    refine ⟨⟨H, hH⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact Functor.curry.mapIso ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i _ ≪≫ eqToIso (DeligneSum.box_comp_extend (k := k) B.obj)) ≪≫
      (Functor.currying.unitIso.app B.obj).symm⟩
  exact { faithful := hfaith, full := hfull, essSurj := hess }

section Converse

variable [IsAlgClosed k] [MonoidalCategory C] [IsFusion k C] [MonoidalCategory D] [IsFusion k D]

/-- The lists of pairs of two fusion categories are semisimple and locally finite. -/
theorem DeligneSum.isLocallyFinite_and_isSemisimple :
    IsLocallyFinite k (DeligneSum k C D) ∧ IsSemisimple (DeligneSum k C D) := by
  have hT := DeligneSum.isDeligneProduct_box k C D
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have := hT.hasFiniteBiproducts
  let S : SimpleClass C × SimpleClass D → DeligneSum k C D :=
    fun p => (DeligneSum.box k C D).obj (p.1.out, p.2.out)
  have o : HomOrthogonal S :=
    hT.homOrthogonal SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.1.out inferInstance f)
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.2.out inferInstance f)
  have hschur := SemisimpleAbelian.eq_zero_or_isIso_of_split k S hs
    fun i j hij f => o.eq_zero hij f
  have hdec : ∀ X : DeligneSum k C D, ∃ (n : ℕ) (c : Fin n → SimpleClass C × SimpleClass D)
      (b : Bicone fun a => S (c a)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := fun X => by
    obtain ⟨DX⟩ := hT.nonempty_decomposition_out X
    obtain ⟨b, hb, hbil⟩ := DX.exists_bicone
    exact ⟨DX.n, DX.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩
  refine ⟨SemisimpleAbelian.isLocallyFinite_of_family k S hschur (fun i j => ?_) hdec,
    SemisimpleAbelian.isSemisimple_of_family S hschur hdec⟩
  exact DeligneSum.finiteDimensional_hom k C D (IsLocallyFinite.finite_hom (k := k) (C := C))
    (IsLocallyFinite.finite_hom (k := k) (C := D)) (S i) (S j)

/-- **Semisimple Deligne tensor products.** A Deligne tensor product of fusion categories over
an algebraically closed field is their completion under finite direct sums. -/
theorem IsDeligneTensorProduct.isDeligneProduct
    (h : IsDeligneTensorProduct k (Functor.curry.obj T)) : IsDeligneProduct k T := by
  obtain ⟨_, _⟩ := DeligneSum.isLocallyFinite_and_isSemisimple (k := k) (C := C) (D := D)
  have h0 := DeligneSum.isDeligneProduct_box k C D
  obtain ⟨e, he, ⟨φ⟩⟩ := h0.isDeligneTensorProduct.exists_equivalence h
  have := he.1
  have := he.2.1
  have φ' : Functor.curry.obj (DeligneSum.box k C D ⋙ e.functor) ≅ Functor.curry.obj T := φ
  exact (h0.comp_isEquivalence e.functor).of_natIso
    ((Functor.currying.counitIso.app (DeligneSum.box k C D ⋙ e.functor)).symm ≪≫
      Functor.uncurry.mapIso φ' ≪≫ Functor.currying.counitIso.app T)

end Converse

end TensorCat
