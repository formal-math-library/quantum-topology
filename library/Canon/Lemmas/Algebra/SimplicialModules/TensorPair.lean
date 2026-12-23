import Canon.Lemmas.Algebra.SimplicialModules.TensorComplex

/-!
# The tensor product of two complexes of simplicial modules, under a name

The tensor product of two complexes of modules over a simplicial ring with the inclusions of its
bidegrees, maps out of it and maps between such products.  It has a name, so that two of them are
compared factor by factor.

## Main definitions and results

* `SimplicialDifferential.tensorPair K L`, with the inclusions `tensorPairι`.
* `SimplicialDifferential.tensorPairHom`: maps out of it, given on the bidegrees.
* `SimplicialDifferential.tensorPairMap`: maps between tensor products.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory Limits TensorProduct

namespace HomologicalComplex

variable {V : Type*} [Category* V] [MonoidalCategory V] [Preadditive V] [MonoidalPreadditive V]
  {K K' L L' M : ChainComplex V ℤ} [HasTensor K L] [HasTensor K' L']

/-- The differential of a tensor product on a bidegree. -/
theorem ιTensorObj_d {p q m m' : ℤ} (h : p + q = m) (hp : p - 1 + q = m') (hq : p + (q - 1) = m') :
    ιTensorObj K L p q m h ≫ (tensorObj K L).d m m' =
      K.d p (p - 1) ▷ L.X q ≫ ιTensorObj K L (p - 1) q m' hp +
        (p.negOnePow : ℤ) • (K.X p ◁ L.d q (q - 1) ≫ ιTensorObj K L p (q - 1) m' hq) := by
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℤ).Rel p (p - 1) from
      sub_add_cancel p 1) q m' hp,
    mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.down ℤ).Rel q (q - 1) from
      sub_add_cancel q 1) m' hq]
  change (1 : ℤˣ) • _ + p.negOnePow • _ = _
  rw [one_smul, Units.smul_def]
  rfl

/-- Maps on the bidegrees that respect the differentials, as a map of complexes. -/
noncomputable def tensorObjHom (f : ∀ p q m : ℤ, p + q = m → (K.X p ⊗ L.X q ⟶ M.X m))
    (hf : ∀ p q m m' h hp hq, f p q m h ≫ M.d m m' = K.d p (p - 1) ▷ L.X q ≫ f (p - 1) q m' hp +
      (p.negOnePow : ℤ) • (K.X p ◁ L.d q (q - 1) ≫ f p (q - 1) m' hq)) : tensorObj K L ⟶ M where
  f m := mapBifunctorDesc fun p q h => f p q m h
  comm' m m' hm := mapBifunctor.hom_ext fun p q h => by
    replace h : p + q = m := h
    replace hm : m' + 1 = m := hm
    have hp : p - 1 + q = m' := by omega
    have hq : p + (q - 1) = m' := by omega
    have e : ∀ a b c (h : a + b = c), ιTensorObj K L a b c h ≫
        mapBifunctorDesc (fun p q h => f p q c h) = f a b c h := fun a b c h =>
      ι_mapBifunctorDesc _ a b h
    refine (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) (e p q m h)).trans
      (hf p q m m' h hp hq)).trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (ιTensorObj_d h hp hq)).symm.trans (Category.assoc _ _ _))
    rw [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc, Category.assoc, e, e]

theorem ιTensorObj_tensorObjHom (f : ∀ p q m : ℤ, p + q = m → (K.X p ⊗ L.X q ⟶ M.X m))
    (hf : ∀ p q m m' h hp hq, f p q m h ≫ M.d m m' = K.d p (p - 1) ▷ L.X q ≫ f (p - 1) q m' hp +
      (p.negOnePow : ℤ) • (K.X p ◁ L.d q (q - 1) ≫ f p (q - 1) m' hq)) (p q m : ℤ)
    (h : p + q = m) : ιTensorObj K L p q m h ≫ (tensorObjHom f hf).f m = f p q m h :=
  show ιTensorObj K L p q m h ≫ mapBifunctorDesc (fun p q h => f p q m h) = f p q m h from
    ι_mapBifunctorDesc _ p q h

theorem ιTensorObj_tensorHom (f : K ⟶ K') (g : L ⟶ L') (p q m : ℤ) (h : p + q = m) :
    ιTensorObj K L p q m h ≫ (tensorHom f g).f m =
      f.f p ▷ L.X q ≫ K'.X p ◁ g.f q ≫ ιTensorObj K' L' p q m h :=
  ι_mapBifunctorMap f g _ _ p q m h

theorem tensorHom_id_id : tensorHom (𝟙 K) (𝟙 L) = 𝟙 (tensorObj K L) :=
  hom_ext _ _ fun m => mapBifunctor.hom_ext fun p q hpq => by simp [ι_mapBifunctorMap]

theorem tensorHom_comp_tensorHom {K'' L'' : ChainComplex V ℤ}
    [HasTensor K'' L''] (f : K ⟶ K') (f' : K' ⟶ K'') (g : L ⟶ L') (g' : L' ⟶ L'') :
    tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') :=
  hom_ext _ _ fun m => mapBifunctor.hom_ext fun p q hpq => by
    simp [ι_mapBifunctorMap, ι_mapBifunctorMap_assoc, whisker_exchange_assoc]

end HomologicalComplex

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}} {K K' K'' L L' L'' M : ModuleComplex A}

variable (K L) in
/-- The tensor product of two complexes. -/
noncomputable def tensorPair : ModuleComplex A :=
  HomologicalComplex.tensorObj K L

variable (K L) in
/-- The inclusion of a bidegree. -/
noncomputable def tensorPairι (p q m : ℤ) (h : p + q = m) : K.X p ⊗ L.X q ⟶ (tensorPair K L).X m :=
  HomologicalComplex.ιTensorObj K L p q m h

/-- Maps out of a degree agree when they agree on the bidegrees. -/
theorem tensorPair_hom_ext {m : ℤ} {N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    {f g : (tensorPair K L).X m ⟶ N}
    (h : ∀ p q (h : p + q = m), tensorPairι K L p q m h ≫ f = tensorPairι K L p q m h ≫ g) :
    f = g :=
  HomologicalComplex.mapBifunctor.hom_ext h

/-- Maps on the bidegrees that respect the differentials, as a map of complexes. -/
noncomputable def tensorPairHom (f : ∀ p q m : ℤ, p + q = m → (K.X p ⊗ L.X q ⟶ M.X m))
    (hf : ∀ p q m m' h hp hq, f p q m h ≫ M.d m m' = K.d p (p - 1) ▷ L.X q ≫ f (p - 1) q m' hp +
      (p.negOnePow : ℤ) • (K.X p ◁ L.d q (q - 1) ≫ f p (q - 1) m' hq)) : tensorPair K L ⟶ M :=
  HomologicalComplex.tensorObjHom f hf

theorem tensorPairι_hom (f : ∀ p q m : ℤ, p + q = m → (K.X p ⊗ L.X q ⟶ M.X m))
    (hf : ∀ p q m m' h hp hq, f p q m h ≫ M.d m m' = K.d p (p - 1) ▷ L.X q ≫ f (p - 1) q m' hp +
      (p.negOnePow : ℤ) • (K.X p ◁ L.d q (q - 1) ≫ f p (q - 1) m' hq)) (p q m : ℤ)
    (h : p + q = m) : tensorPairι K L p q m h ≫ (tensorPairHom f hf).f m = f p q m h :=
  HomologicalComplex.ιTensorObj_tensorObjHom f hf p q m h

/-- The tensor product of two maps of complexes. -/
noncomputable def tensorPairMap (f : K ⟶ K') (g : L ⟶ L') : tensorPair K L ⟶ tensorPair K' L' :=
  HomologicalComplex.tensorHom f g

theorem tensorPairι_map (f : K ⟶ K') (g : L ⟶ L') (p q m : ℤ) (h : p + q = m) :
    tensorPairι K L p q m h ≫ (tensorPairMap f g).f m =
      f.f p ▷ L.X q ≫ K'.X p ◁ g.f q ≫ tensorPairι K' L' p q m h :=
  HomologicalComplex.ιTensorObj_tensorHom f g p q m h

/-- Squares of maps out of tensor products commute when they do on the bidegrees. -/
theorem commSq_tensorPairMap {M' : ModuleComplex A} {f : K ⟶ K'} {g : L ⟶ L'} {i : M ⟶ M'}
    {φ : tensorPair K L ⟶ M} {φ' : tensorPair K' L' ⟶ M'}
    {ψ : ∀ p q m : ℤ, p + q = m → (K.X p ⊗ L.X q ⟶ M.X m)}
    {ψ' : ∀ p q m : ℤ, p + q = m → (K'.X p ⊗ L'.X q ⟶ M'.X m)}
    (hφ : ∀ p q m h, tensorPairι K L p q m h ≫ φ.f m = ψ p q m h)
    (hφ' : ∀ p q m h, tensorPairι K' L' p q m h ≫ φ'.f m = ψ' p q m h)
    (h : ∀ p q m h, f.f p ▷ L.X q ≫ K'.X p ◁ g.f q ≫ ψ' p q m h = ψ p q m h ≫ i.f m) :
    CommSq (tensorPairMap f g) φ φ' i where
  w := HomologicalComplex.hom_ext _ _ fun m => tensorPair_hom_ext fun p q hm => by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, ← Category.assoc,
      tensorPairι_map, Category.assoc, Category.assoc, hφ, hφ']
    exact h p q m hm

theorem tensorPairMap_id (K L : ModuleComplex A) : tensorPairMap (𝟙 K) (𝟙 L) = 𝟙 _ :=
  HomologicalComplex.tensorHom_id_id

theorem tensorPairMap_comp (f : K ⟶ K') (f' : K' ⟶ K'') (g : L ⟶ L') (g' : L' ⟶ L'') :
    tensorPairMap f g ≫ tensorPairMap f' g' = tensorPairMap (f ≫ f') (g ≫ g') :=
  HomologicalComplex.tensorHom_comp_tensorHom f f' g g'

/-- Tensoring with a complex is the tensor product with its identity. -/
theorem exists_iso_tensorWith (M : ModuleComplex A) :
    ∃ i : ∀ K, (tensorWith M).obj K ≅ tensorPair K M, ∀ {K L} (f : K ⟶ L),
      (tensorWith M).map f ≫ (i L).hom = (i K).hom ≫ tensorPairMap f (𝟙 M) :=
  ⟨fun _ => Iso.refl _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

end SimplicialDifferential
