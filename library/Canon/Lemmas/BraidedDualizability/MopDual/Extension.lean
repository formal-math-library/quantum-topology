/-
Families and functors of two variables extended along Deligne–Kelly products.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.Lemmas.PrTensor.EilenbergWatts

/-!
# Extensions along dense functors

* `BraidedDualizability.TensDual.isCocontDense_unit`: the vector space `k` is dense.
* `IsCocontDense.isCocontinuousLinear_flip`: cocontinuity in a parameter is checked on a dense
  functor.
* `exists_family`: a family of cocontinuous bilinear functors extends along a product.
* `exists_bifunctor_iso`: a functor on pairs of pairs that is cocontinuous linear in each of the
  four variables extends to a functor of two variables on the two products.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits PrTensor

universe u v₁ u₁

variable {k : Type u} [Field k]

/-- The vector space `k`, as a functor on one object, is dense for cocontinuous functors. -/
theorem isCocontDense_unit :
    IsCocontDense k (Discrete.functor fun _ : PUnit.{1} => ModuleCat.of k k) := by
  intro L _ _ _ _ F G hF hG
  have := hF.1
  have := hF.2.1
  have := hF.2.2
  have := hG.1
  have := hG.2.1
  refine ⟨fun γ γ' h => PrTensorLemmas.natTrans_ext_of_app_unit
    (congrArg (fun t => t.app ⟨PUnit.unit⟩) h), fun τ => ?_⟩
  obtain ⟨α, hα⟩ := PrTensorLemmas.exists_natTrans_app_unit F G (τ.app ⟨PUnit.unit⟩)
  exact ⟨α, NatTrans.ext (funext fun ⟨⟨⟩⟩ => hα)⟩

variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]

/-- A colimit of cocontinuous linear functors is cocontinuous linear. -/
private theorem isCocontinuousLinear_colimit [HasColimitsOfSize.{u, u} L]
    {I : Type u} [Category.{u} I] (W : I ⥤ P ⥤ L)
    (hW : ∀ i, IsCocontinuousLinear k (W.obj i)) : IsCocontinuousLinear k (colimit W) := by
  refine ⟨⟨fun {p q} f g => ?_⟩, ⟨fun {p q} f r => ?_⟩, ?_⟩
  · refine colimit_obj_ext fun i => ?_
    have := (hW i).1
    rw [Preadditive.comp_add, ← NatTrans.naturality, ← NatTrans.naturality,
      ← NatTrans.naturality, Functor.map_add, Preadditive.add_comp]
  · refine colimit_obj_ext fun i => ?_
    have := (hW i).1
    have := (hW i).2.1
    rw [CategoryTheory.Linear.comp_smul, ← NatTrans.naturality, ← NatTrans.naturality,
      Functor.map_smul, CategoryTheory.Linear.smul_comp]
  · have : PreservesColimitsOfSize.{u, u} W.flip :=
      ⟨fun {I'} _ => preservesColimitsOfShape_of_evaluation W.flip I' fun i => by
        have := (hW i).2.2
        exact (inferInstance : PreservesColimitsOfShape I' (W.obj i))⟩
    have : PreservesColimitsOfSize.{u, u} (colim : (I ⥤ L) ⥤ L) :=
      colimConstAdj.leftAdjoint_preservesColimits
    exact preservesColimits_of_natIso (colimitIsoFlipCompColim W).symm

section Dense

variable {X : Type u₁} [Category.{v₁} X] {U : X ⥤ P}

/-- A transformation of cocontinuous linear functors that is invertible on a dense functor is
invertible. -/
theorem IsCocontDense.isIso_of_isIso_app (hU : IsCocontDense k U) {F G : P ⥤ L}
    (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G) (γ : F ⟶ G)
    (h : ∀ x, IsIso (γ.app (U.obj x))) : IsIso γ := by
  obtain ⟨e, he⟩ := hU.exists_natIso hF hG (fun x => asIso (γ.app (U.obj x)))
    (fun f => γ.naturality _)
  rw [hU.natTrans_ext hF hG (γ := γ) (γ' := e.hom) fun x => (he x).symm]
  infer_instance

/-- A family of cocontinuous linear functors depends cocontinuously and linearly on its
parameter at every object as soon as it does on a dense functor. -/
theorem IsCocontDense.isCocontinuousLinear_flip (hU : IsCocontDense k U)
    {J : Type (u + 1)} [Category.{u} J] [Preadditive J] [Linear k J] (V : J ⥤ P ⥤ L)
    (hV : ∀ j, IsCocontinuousLinear k (V.obj j))
    (hgen : ∀ x, IsCocontinuousLinear k (V.flip.obj (U.obj x))) (p : P) :
    IsCocontinuousLinear k (V.flip.obj p) := by
  have : HasColimitsOfSize.{u, u} L :=
    PrTensorLemmas.hasColimits_of_isLocallyPresentable ‹IsLocallyPresentable.{u} L›
  refine ⟨⟨fun {j j'} f g => ?_⟩, ⟨fun {j j'} f r => ?_⟩,
    ⟨fun {J'} _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩⟩
  · have e : V.map (f + g) = V.map f + V.map g :=
      hU.natTrans_ext (hV j) (hV j') fun x => by
        have := (hgen x).1
        simpa using (V.flip.obj (U.obj x)).map_add (f := f) (g := g)
    simpa using congrArg (fun t => t.app p) e
  · have e : V.map (r • f) = r • V.map f :=
      hU.natTrans_ext (hV j) (hV j') fun x => by
        have := (hgen x).2.1
        simpa using (V.flip.obj (U.obj x)).map_smul (R := k) (r := r) (f := f)
    simpa using congrArg (fun t => t.app p) e
  · have hH := isCocontinuousLinear_colimit (k := k) (K ⋙ V) fun j => hV (K.obj j)
    have : IsIso ((colimit.isColimit (K ⋙ V)).desc (V.mapCocone c)) := by
      refine hU.isIso_of_isIso_app hH (hV c.pt) _ fun x => ?_
      let E := (evaluation P L).obj (U.obj x)
      have := (hgen x).2.2
      have h₁ : IsColimit (E.mapCocone (V.mapCocone c)) :=
        isColimitOfPreserves (V.flip.obj (U.obj x)) hc
      have h₂ : IsColimit (E.mapCocone (colimit.cocone (K ⋙ V))) :=
        isColimitOfPreserves E (colimit.isColimit _)
      have e : E.map ((colimit.isColimit (K ⋙ V)).desc (V.mapCocone c)) =
          (h₂.coconePointUniqueUpToIso h₁).hom :=
        h₂.hom_ext fun j => by
          rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
          exact congrArg (fun t => NatTrans.app t (U.obj x))
            ((colimit.isColimit (K ⋙ V)).fac (V.mapCocone c) j)
      change IsIso (E.map _)
      rw [e]
      infer_instance
    exact ⟨isColimitOfPreserves ((evaluation P L).obj p)
      ((colimit.isColimit (K ⋙ V)).ofPointIso (t := V.mapCocone c))⟩

end Dense

section Product

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] {B : M × N ⥤ P}

/-- A family of cocontinuous bilinear functors on pairs is the restriction of a family of
cocontinuous linear functors on the product. -/
theorem exists_family (hB : IsDeligneKellyProduct k (Functor.curry.obj B))
    {Z : Type u₁} [Category.{v₁} Z] (F : Z ⥤ M × N ⥤ L)
    (hF : ∀ z, IsCocontinuousBilinear k (Functor.curry.obj (F.obj z))) :
    ∃ T : Z ⥤ P ⥤ L, (∀ z, IsCocontinuousLinear k (T.obj z)) ∧
      Nonempty (T ⋙ (Functor.whiskeringLeft (M × N) P L).obj B ≅ F) := by
  choose G hG e using fun z => exists_linearExtension hB (F.obj z) (hF z)
  let e' := fun z => (e z).some
  have hd : IsCocontDense k B := by
    have h := isCocontDense_product hB
    rwa [Functor.uncurry_obj_curry_obj] at h
  choose η hη using fun {z z' : Z} (f : z ⟶ z') => (hd L (G z) (G z') (hG z) (hG z')).2
    ((e' z).hom ≫ F.map f ≫ (e' z').inv)
  let T : Z ⥤ P ⥤ L :=
    { obj := G
      map := fun f => η f
      map_id := fun z => (hd L _ _ (hG z) (hG z)).1 (by simp [hη])
      map_comp := fun {z _ z''} f g => (hd L _ _ (hG z) (hG z'')).1 (by simp [hη]) }
  exact ⟨T, hG, ⟨NatIso.ofComponents e' fun f => by
    change Functor.whiskerLeft B (η f) ≫ _ = _
    simp [hη]⟩⟩

variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']

/-- A functor on pairs of pairs, cocontinuous linear in each of the four variables, is the
restriction to the objects `m ⊠ n` and `m' ⊠ n'` of a functor of two variables on two
Deligne–Kelly products that is cocontinuous linear in each variable. -/
theorem exists_bifunctor_iso {T : M ⥤ N ⥤ P} (hT : PrTensor.IsDeligneKellyProduct k T)
    {T' : M' ⥤ N' ⥤ P'} (hT' : PrTensor.IsDeligneKellyProduct k T')
    (Φ : M × N ⥤ M' × N' ⥤ L)
    (h₁ : ∀ x, PrTensor.IsCocontinuousBilinear k (Functor.curry.obj (Φ.obj x)))
    (h₂ : ∀ y, PrTensor.IsCocontinuousBilinear k (Functor.curry.obj (Φ.flip.obj y))) :
    ∃ F : P ⥤ P' ⥤ L, PrTensor.IsCocontinuousBilinear k F ∧
      Nonempty (Functor.uncurry.obj T ⋙ F ⋙
        (Functor.whiskeringLeft (M' × N') P' L).obj (Functor.uncurry.obj T') ≅ Φ) := by
  have hB : IsDeligneKellyProduct k (Functor.curry.obj (Functor.uncurry.obj T)) :=
    hT.of_iso (Functor.currying.unitIso.app T)
  have hB' : IsDeligneKellyProduct k (Functor.curry.obj (Functor.uncurry.obj T')) :=
    hT'.of_iso (Functor.currying.unitIso.app T')
  obtain ⟨S, hS, ⟨eS⟩⟩ := exists_family hB' Φ h₁
  let eS' : ∀ y, S.flip.obj ((Functor.uncurry.obj T').obj y) ≅ Φ.flip.obj y := fun y =>
    NatIso.ofComponents (fun x => (eS.app x).app y) fun f =>
      congrArg (fun t => t.app y) (eS.hom.naturality f)
  have hd' := isCocontDense_product hT'
  have hS' : ∀ q, IsCocontinuousBilinear k (Functor.curry.obj (S.flip.obj q)) := fun q =>
    ⟨fun m => hd'.isCocontinuousLinear_flip (Prod.sectR m N ⋙ S) (fun _ => hS _)
        (fun y => ((h₂ y).1 m).of_iso
          (Functor.isoWhiskerLeft (Prod.sectR m N) (eS' y).symm)) q,
      fun n => hd'.isCocontinuousLinear_flip (Prod.sectL M n ⋙ S) (fun _ => hS _)
        (fun y => ((h₂ y).2 n).of_iso
          (Functor.isoWhiskerLeft (Prod.sectL M n) (eS' y).symm)) q⟩
  obtain ⟨R, hR, ⟨eR⟩⟩ := exists_family hB S.flip hS'
  let eR' : ∀ x, R.flip.obj ((Functor.uncurry.obj T).obj x) ≅ S.obj x := fun x =>
    NatIso.ofComponents (fun q => (eR.app q).app x) fun f =>
      congrArg (fun t => t.app x) (eR.hom.naturality f)
  refine ⟨R.flip, ⟨fun p => (isCocontDense_product hT).isCocontinuousLinear_flip R hR
    (fun x => (hS x).of_iso (eR' x).symm) p, hR⟩, ⟨?_⟩⟩
  refine NatIso.ofComponents (fun x => Functor.isoWhiskerLeft _ (eR' x) ≪≫ eS.app x) ?_
  intro x x' f
  ext y
  have a := (eR.hom.app ((Functor.uncurry.obj T').obj y)).naturality f
  have b := congrArg (fun t => t.app y) (eS.hom.naturality f)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) b).trans (Category.assoc _ _ _).symm)))

end Product

end BraidedDualizability.TensDual
