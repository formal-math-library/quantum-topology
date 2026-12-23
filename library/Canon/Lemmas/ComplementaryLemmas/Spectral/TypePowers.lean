import Canon.Lemmas.ComplementaryLemmas.Spectral.InvertibleMaps
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypePresentation

/-!
# Maps out of the powers of a commutative monoid

In a presentation of the opposite of the category of types a map `Mⁿ → B` is a function from the
points of `B` to `Mⁿ`. So a map `M → B` is an invertible point of the spectrum of the commutative
monoid `M` exactly when its values are units.

## Main results

* `ComplementaryLemmas.TypePresentation.isInvertibleVertex_of_forall_isUnit`
* `ComplementaryLemmas.TypePresentation.exists_iso_of_values`
-/

noncomputable section

open CategoryTheory Limits Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

namespace TypeFamily

variable {M : Type} [CommMonoid M] {𝒞 : Type 1} [SmallCategory 𝒞]
  {N : (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ ⥤ 𝒞} {Φ : 𝒞 ⥤ Typeᵒᵖ}
  (θ : N ⋙ Φ ≅ sectionOver M ⋙ prodOver)

/-- The function to `Mⁿ` of a map out of the `n`-th power of `M`. -/
def powerValue {n : FinBasedSet.Skel} {B : 𝒞} (f : N.obj (op (AsSmall.up.obj n)) ⟶ B)
    (b : (Φ.obj B).unop) : Fin n → M :=
  (θ.inv.app (op (AsSmall.up.obj n)) ≫ Φ.map f).unop b

theorem powerValue_map {m n : FinBasedSet.Skel} (φ : m ⟶ n) {B : 𝒞}
    (f : N.obj (op (AsSmall.up.obj m)) ⟶ B) (b : (Φ.obj B).unop) (i : Fin n) :
    powerValue θ (N.map (AsSmall.up.map φ).op ≫ f) b i =
      fibreProd M φ.hom.hom.toFun i fun j _ => powerValue θ f b j := by
  have h : θ.inv.app (op (AsSmall.up.obj n)) ≫ Φ.map (N.map (AsSmall.up.map φ).op ≫ f) =
      (sectionOver M ⋙ prodOver).map (AsSmall.up.map φ).op ≫
        θ.inv.app (op (AsSmall.up.obj m)) ≫ Φ.map f := by
    rw [Φ.map_comp, ← Category.assoc, ← Category.assoc, θ.inv.naturality]
    rfl
  exact congrFun (congrArg (fun g => g.unop b) h) i

theorem powerValue_comp {n : FinBasedSet.Skel} {B C : 𝒞} (f : N.obj (op (AsSmall.up.obj n)) ⟶ B)
    (g : B ⟶ C) (c : (Φ.obj C).unop) :
    powerValue θ (f ≫ g) c = powerValue θ f ((Φ.map g).unop c) := by
  unfold powerValue
  rw [Φ.map_comp, ← Category.assoc]
  rfl

theorem powerValue_bijective [Φ.IsEquivalence] {n : FinBasedSet.Skel} {B : 𝒞} : Function.Bijective
    (powerValue θ : (N.obj (op (AsSmall.up.obj n)) ⟶ B) → (Φ.obj B).unop → Fin n → M) := by
  refine ⟨fun f g h => Φ.map_injective ?_, fun k => ?_⟩
  · refine (cancel_epi (θ.inv.app (op (AsSmall.up.obj n)))).1 (Quiver.Hom.unop_inj ?_)
    exact ConcreteCategory.hom_ext _ _ fun b => congrFun h b
  · let k' : (sectionOver M ⋙ prodOver).obj (op (AsSmall.up.obj n)) ⟶ Φ.obj B :=
      (TypeCat.ofHom k).op
    refine ⟨Φ.preimage (θ.hom.app (op (AsSmall.up.obj n)) ≫ k'), funext fun b => ?_⟩
    have h : θ.inv.app (op (AsSmall.up.obj n)) ≫
        Φ.map (Φ.preimage (θ.hom.app (op (AsSmall.up.obj n)) ≫ k')) = k' := by
      rw [Φ.map_preimage, Iso.inv_hom_id_app_assoc]
    exact congrArg (fun g : _ ⟶ Φ.obj B => g.unop b) h

theorem fibreProd_fold (n : ℕ) (i : Fin 1) (z : Fin n → M) :
    fibreProd M (FinBasedSet.fold n).hom.hom.toFun i (fun j _ => z j) = ∏ j, z j :=
  Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun j => fold_eq j i)
    (fun j : {_j : Fin n // _} => z j.1) z fun _ => rfl

/-- A map out of `M` has a partner exactly when its values are units. -/
theorem exists_partner_iff_isUnit [Φ.IsEquivalence] {B : 𝒞}
    (f : N.obj (op (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)))) ⟶ B) :
    (∃ (g : N.obj (op (AsSmall.up.obj (show FinBasedSet.Skel from (2 : ℕ)))) ⟶ B)
      (g₀ : N.obj (op (AsSmall.up.obj (show FinBasedSet.Skel from (0 : ℕ)))) ⟶ B),
      N.map (AsSmall.up.map (FinBasedSet.rho 2 0)).op ≫ g = f ∧
        N.map (AsSmall.up.map (FinBasedSet.fold 2)).op ≫ g =
          N.map (AsSmall.up.map (FinBasedSet.fold 0)).op ≫ g₀) ↔
      ∀ b, IsUnit (powerValue θ f b (0 : Fin 1)) := by
  constructor
  · rintro ⟨g, g₀, rfl, h⟩ b
    have h' := congrArg (fun f => powerValue θ f b (0 : Fin 1)) h
    rw [powerValue_map, powerValue_map, fibreProd_fold, fibreProd_fold, Fin.prod_univ_two,
      Fin.prod_univ_zero] at h'
    rw [powerValue_map, fibreProd_rho]
    exact IsUnit.of_mul_eq_one _ h'
  · intro h
    obtain ⟨g, hg⟩ := (powerValue_bijective θ).2
      fun b => ![powerValue θ f b (0 : Fin 1), ((h b).unit⁻¹ : Mˣ)]
    obtain ⟨g₀, -⟩ := (powerValue_bijective θ (n := (0 : ℕ)) (B := B)).2 fun _ => Fin.elim0
    refine ⟨g, g₀, (powerValue_bijective θ).1 (funext fun b => funext fun i => ?_),
      (powerValue_bijective θ).1 (funext fun b => funext fun i => ?_)⟩
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [powerValue_map, fibreProd_rho, hg]
      rfl
    · rw [powerValue_map, powerValue_map, fibreProd_fold, fibreProd_fold, hg, Fin.prod_univ_two,
        Fin.prod_univ_zero]
      exact (h b).mul_val_inv

end TypeFamily

namespace TypePresentation

variable {X : SSet.{1}} {q : X ⟶ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ} (D : TypePresentation q)
  (M : Type) [CommMonoid M]

/-- The points of the spectrum of `M` are the maps out of the powers of `M`. -/
theorem exists_mapsOut :
    ∃ e : nerve (MapsOut (D.powers M)) ≅ mapsFromTotal ((D.coalgebra M).sec ≫ D.tensor.toMap),
      e.hom ≫ mapsFrom ((D.coalgebra M).sec ≫ D.tensor.toMap) =
        mapsOutProj (D.powers M) ≫ D.fibre.hom ▷ _ := by
  rw [sec_comp_toMap]
  exact exists_iso_mapsOut _ _

variable {M}

/-- If every element of `M` is invertible, every point over `⟨1⟩` of the spectrum of `M` is. -/
theorem isInvertibleVertex_of_forall_isUnit (h : ∀ m : M, IsUnit m)
    {v : (mapsFromTotal ((D.coalgebra M).sec ≫ D.tensor.toMap)) _⦋0⦌}
    (hv : (mapsFrom ((D.coalgebra M).sec ≫ D.tensor.toMap) ≫ snd _ _).app _ v =
      finPointedVertex 1) :
    IsInvertibleVertex (mapsFrom ((D.coalgebra M).sec ≫ D.tensor.toMap)) v := by
  obtain ⟨e, he⟩ := D.exists_mapsOut M
  obtain ⟨x, rfl⟩ : ∃ x, e.hom.app _ x = v :=
    ⟨e.inv.app _ v, congrArg (fun q : mapsFromTotal _ ⟶ _ => q.app _ v) e.inv_hom_id⟩
  refine isInvertibleVertex_map e.hom D.fibre.hom he ?_
  have hx : (mapsOutProj (D.powers M) ≫ snd _ _).app _ x = finPointedVertex 1 :=
    (congrArg Prod.snd (congrArg (fun q : nerve _ ⟶ _ => q.app _ x) he)).symm.trans hv
  obtain ⟨⟨⟨B, n⟩, f⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain rfl : n = AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)) :=
    nerveEquiv.symm.injective hx
  exact (isInvertibleVertex_iff (N := D.powers M) f).2
    ((TypeFamily.exists_partner_iff_isUnit (D.powersPoints M) f).2 fun b => h _)

/-- The nerves of the categories of elements of isomorphic functors are isomorphic. -/
def nerveElementsIso {𝒞 : Type 1} [SmallCategory 𝒞] {A B : 𝒞 ⥤ Type 1} (α : A ≅ B) :
    nerve A.Elements ≅ nerve B.Elements where
  hom := nerveMap (CategoryOfElements.map α.hom)
  inv := nerveMap (CategoryOfElements.map α.inv)
  hom_inv_id := congrArg (fun σ : A ⟶ A => nerveMap (CategoryOfElements.map σ)) α.hom_inv_id
  inv_hom_id := congrArg (fun σ : B ⟶ B => nerveMap (CategoryOfElements.map σ)) α.inv_hom_id

/-- A set-valued functor of `(B, ⟨n⟩)` whose values are the functions from the points of `B` to
`Mⁿ` is the spectrum of `M`. -/
theorem exists_iso_of_values
    (A : Functor.Fiber D.length opOne.{1} × AsSmall.{1} FinBasedSet.Skel ⥤ Type 1)
    (α : ∀ (B : Functor.Fiber D.length opOne.{1}) (n : FinBasedSet.Skel),
      A.obj (B, AsSmall.up.obj n) → (D.points.obj B).unop → Fin n → M)
    (hα : ∀ B n, Function.Bijective (α B n))
    (h : ∀ {B C : Functor.Fiber D.length opOne.{1}} (g : B ⟶ C) {m n : FinBasedSet.Skel}
      (φ : m ⟶ n) (a : A.obj (B, AsSmall.up.obj m)) (c : (D.points.obj C).unop) (i : Fin n),
      α C n (A.map (g, AsSmall.up.map φ) a) c i = TypeFamily.fibreProd M φ.hom.hom.toFun i
        fun j _ => α B m a ((D.points.map g).unop c) j) :
    ∃ e : nerve A.Elements ≅ mapsFromTotal ((D.coalgebra M).sec ≫ D.tensor.toMap),
      e.hom ≫ mapsFrom ((D.coalgebra M).sec ≫ D.tensor.toMap) =
        nerveMap (CategoryOfElements.π A) ≫ (InfinityCat.nerveProdIso _ _).hom ≫
          D.fibre.hom ▷ _ := by
  obtain ⟨e, he⟩ := D.exists_mapsOut M
  let β (x : Functor.Fiber D.length opOne.{1} × AsSmall.{1} FinBasedSet.Skel) :
      A.obj x ≃ ((D.powers M).obj (op x.2) ⟶ x.1) :=
    (Equiv.ofBijective _ (hα x.1 (AsSmall.down.obj x.2))).trans
      (Equiv.ofBijective _ (TypeFamily.powerValue_bijective (D.powersPoints M))).symm
  let σ : A ≅ sourceTarget (D.powers M) ⋙ Functor.hom _ :=
    NatIso.ofComponents (fun x => (β x).toIso) fun {x y} f => ?_
  · refine ⟨nerveElementsIso σ ≪≫ e, ?_⟩
    rw [Iso.trans_hom, Category.assoc, he]
    rfl
  · obtain ⟨B, ⟨m⟩⟩ := x
    obtain ⟨C, ⟨n⟩⟩ := y
    obtain ⟨g, ⟨φ⟩⟩ := f
    have hβ (B : Functor.Fiber D.length opOne.{1}) (n : FinBasedSet.Skel)
        (a : A.obj (B, AsSmall.up.obj n)) : TypeFamily.powerValue (D.powersPoints M)
          (β (B, AsSmall.up.obj n) a) = α B n a :=
      (Equiv.ofBijective _ (TypeFamily.powerValue_bijective (D.powersPoints M))).apply_symm_apply _
    refine ConcreteCategory.hom_ext _ _ fun a =>
      (TypeFamily.powerValue_bijective (D.powersPoints M)).1 (funext fun c => funext fun i => ?_)
    refine (congrFun (congrFun (hβ C n _) c) i).trans ((h g φ a c i).trans ?_)
    refine Eq.trans ?_ (TypeFamily.powerValue_map (D.powersPoints M) φ
      (β (B, AsSmall.up.obj m) a ≫ g) c i).symm
    refine congrArg (TypeFamily.fibreProd M φ.hom.hom.toFun i) (funext fun j => funext fun _ => ?_)
    exact (congrFun ((TypeFamily.powerValue_comp (D.powersPoints M) (β (B, AsSmall.up.obj m) a) g
      c).trans (congrFun (hβ B m a) _)) j).symm

end TypePresentation

end ComplementaryLemmas

end
