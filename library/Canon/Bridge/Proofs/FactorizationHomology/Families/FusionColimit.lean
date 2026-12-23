/-
A covered surface carries the universal multilinear functor of the values at its parts.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.OneMember
import Canon.Bridge.Proofs.FactorizationHomology.Families.UnionRepresentatives

/-!
# The value at a covered surface

Suppose the data on families of unions of planes send the morphisms that cut a union of planes
into parts to morphisms with universal coordinates.  Then, for small surfaces covering a surface,
a multilinear functor of their values that is compatible with the cocones is universal: the
value at the surface is the tensor product of the values at the parts.

* `FamPseudo.IsFusing`: the condition on the data.
* `FamPseudo.isUniversal_of_cover`: the universal functor.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve Surface

namespace DiskFunctor.PathCocone

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor hC P} {M N : C} {A B E : Type*} [Category A] [Category B]
  [Category E]

/-- Isomorphic cocones composed with a morphism. -/
def precompCoconeIso {G G' : F.SliceCocone N A} (e : G ≅ G') (f : M ⟶ N) :
    precompCocone G f ≅ precompCocone G' f where
  hom := ⟨fun D d => e.hom.app D (d ≫ f), fun a _ _ _ => e.hom.comm a _ _ _⟩
  inv := ⟨fun D d => e.inv.app D (d ≫ f), fun a _ _ _ => e.inv.comm a _ _ _⟩
  hom_inv_id := SliceCocone.hom_ext fun D d =>
    congrArg (fun t : G ⟶ G => t.app D (d ≫ f)) e.hom_inv_id
  inv_hom_id := SliceCocone.hom_ext fun D d =>
    congrArg (fun t : G' ⟶ G' => t.app D (d ≫ f)) e.inv_hom_id

variable {K : F.SliceCocone M A} {T : A ⥤ B} {K' : F.SliceCocone M B}
  (e : postcompCocone K T ≅ K') {G G' : B ⥤ E} (τ : T ⋙ G ⟶ T ⋙ G')

/-- A transformation after a functor acts on a cocone isomorphic to a composite with it. -/
def transferMap : postcompCocone K' G ⟶ postcompCocone K' G' where
  app D f :=
    { app := fun x => G.map ((e.inv.app D f).app x) ≫ τ.app ((K.leg D f).obj x) ≫
        G'.map ((e.hom.app D f).app x)
      naturality := fun x y u => natural_paste G G' ((e.inv.app D f).naturality u)
        ((e.hom.app D f).naturality u) (τ.naturality ((K.leg D f).map u)) }
  comm {D D'} a f' f w := NatTrans.ext (funext fun x => by
    change (_ ≫ _ ≫ _) ≫ G'.map _ ≫ 𝟙 _ = (G.map _ ≫ 𝟙 _) ≫ _ ≫ _ ≫ _
    rw [Category.comp_id, Category.comp_id]
    exact natural_paste' G G'
      ((congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans
        (NatTrans.congr_app (e.inv.comm a f' f w) x))
      ((NatTrans.congr_app (e.hom.comm a f' f w) x).trans
        (congrArg (· ≫ _) (Category.comp_id _)))
      (τ.naturality ((K.cell a f' f w).hom.app x)))
where
  natural_paste (G G' : B ⥤ E) {a a' : B} {b b' : B} {u : a ⟶ a'} {v : b ⟶ b'} {i : a ⟶ b}
      {i' : a' ⟶ b'} {h : b ⟶ a} {h' : b' ⟶ a'} {t : G.obj b ⟶ G'.obj b}
      {t' : G.obj b' ⟶ G'.obj b'} (hi : u ≫ i' = i ≫ v) (hh : v ≫ h' = h ≫ u)
      (ht : G.map v ≫ t' = t ≫ G'.map v) :
      G.map u ≫ G.map i' ≫ t' ≫ G'.map h' = (G.map i ≫ t ≫ G'.map h) ≫ G'.map u := by
    rw [← G.map_comp_assoc, hi, G.map_comp_assoc, reassoc_of% ht, ← G'.map_comp, hh,
      G'.map_comp]
    simp only [Category.assoc]
  natural_paste' (G G' : B ⥤ E) {a a' : B} {b b' : B} {u : a ⟶ a'} {v : b ⟶ b'} {i : a ⟶ b}
      {i' : a' ⟶ b'} {h : b ⟶ a} {h' : b' ⟶ a'} {t : G.obj b ⟶ G'.obj b}
      {t' : G.obj b' ⟶ G'.obj b'} (hi : i ≫ v = u ≫ i') (hh : h ≫ u = v ≫ h')
      (ht : G.map v ≫ t' = t ≫ G'.map v) :
      (G.map i ≫ t ≫ G'.map h) ≫ G'.map u = G.map u ≫ G.map i' ≫ t' ≫ G'.map h' :=
    (natural_paste G G' hi.symm hh.symm ht).symm

theorem transferMap_whiskerLeft (η : G ⟶ G') (D : {D : C // P D}) (f : D.1 ⟶ M)
    (x : F.obj D) :
    ((transferMap e (Functor.whiskerLeft T η)).app D f).app x = η.app ((K'.leg D f).obj x) := by
  have h : (e.inv.app D f).app x ≫ (e.hom.app D f).app x = 𝟙 _ :=
    congrArg (fun t : K' ⟶ K' => (t.app D f).app x) e.inv_hom_id
  change G.map _ ≫ η.app _ ≫ G'.map _ = _
  rw [← η.naturality, ← G.map_comp_assoc, h, G.map_id, Category.id_comp]

theorem app_eq_of_transferMap {τ' : T ⋙ G ⟶ T ⋙ G'} {D : {D : C // P D}} {f : D.1 ⟶ M}
    {x : F.obj D}
    (h : ((transferMap e τ).app D f).app x = ((transferMap e τ').app D f).app x) :
    τ.app ((K.leg D f).obj x) = τ'.app ((K.leg D f).obj x) :=
  cancel_paste (i := (⟨(e.inv.app D f).app x, (e.hom.app D f).app x,
    congrArg (fun t : K' ⟶ K' => (t.app D f).app x) e.inv_hom_id,
    congrArg (fun t : postcompCocone K T ⟶ postcompCocone K T => (t.app D f).app x)
      e.hom_inv_id⟩ : (K'.leg D f).obj x ≅ T.obj ((K.leg D f).obj x))) h
where
  cancel_paste {a b : B} (i : a ≅ b) {t t' : G.obj b ⟶ G'.obj b}
      (h : G.map i.hom ≫ t ≫ G'.map i.inv = G.map i.hom ≫ t' ≫ G'.map i.inv) : t = t' :=
    (cancel_mono (G'.map i.inv)).1 ((cancel_epi (G.map i.hom)).1 h)

end DiskFunctor.PathCocone

section Whisker

variable {A B C : Type*} [Category A] [Category B] [Category C]

/-- Composition is bijective between functors isomorphic to functors between which it is. -/
theorem bijective_whiskerLeft_congr {P : A ⥤ B} {G G' H H' : B ⥤ C} (e : G ≅ H) (e' : G' ≅ H')
    (h : Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft P η) :
    Function.Bijective fun η : H ⟶ H' => Functor.whiskerLeft P η := by
  refine ⟨fun η η' hh => ?_, fun θ => ?_⟩
  · have := h.1 (a₁ := e.hom ≫ η ≫ e'.inv) (a₂ := e.hom ≫ η' ≫ e'.inv) (by
      simp only [Functor.whiskerLeft_comp] at hh ⊢
      rw [hh])
    rwa [cancel_epi, cancel_mono] at this
  · obtain ⟨η, hη⟩ := h.2 (Functor.whiskerLeft P e.hom ≫ θ ≫ Functor.whiskerLeft P e'.inv)
    refine ⟨e.inv ≫ η ≫ e'.hom, ?_⟩
    simp only [Functor.whiskerLeft_comp] at hη ⊢
    rw [hη]
    simp [← Functor.whiskerLeft_comp_assoc, ← Functor.whiskerLeft_comp]

end Whisker

/-- Composition with a morphism with universal coordinates is bijective on transformations of the
functors of morphisms to one category with one map of indices. -/
theorem IsUniversalHom.bijective_whiskerLeft_multi {k : Type w} [CommRing k]
    {A B : PrOp.Fam.{w} k} {E : Pr.{w, w, w + 1} k} {e : A ⟶ B} (he : IsUniversalHom e)
    (g g' : B ⟶ PrOp.Fam.single E) (h : PrOp.Fam.Hom.index g = PrOp.Fam.Hom.index g') :
    Function.Bijective fun η : PrOp.Fam.Hom.multi g ⟶ PrOp.Fam.Hom.multi g' =>
      Functor.whiskerLeft (PrOp.Fam.Hom.functor e) η := by
  obtain ⟨P, hP, hPeq⟩ := he.exists_substitution (PrOp.Fam.Hom.index g) (0 : Fin 1)
  obtain ⟨G, hG, hGeq⟩ := exists_coord g rfl (0 : Fin 1)
  obtain ⟨G', hG', hG'eq⟩ := exists_coord g' h.symm (0 : Fin 1)
  refine bijective_whiskerLeft_of_comp _ _ hPeq hGeq hG'eq
    (bijective_whiskerLeft_comap (fun j => B.2 j) Subtype.val_injective G G') ?_
  exact (bijective_whiskerLeft_comap (C := fun i => A.2 i)
    (ι := fun i : {i : Fin A.1 // _} => i.1) Subtype.val_injective (P ⋙ G) (P ⋙ G')).comp
      (hP.bijective (isTested_multi_iff.2 hG) (isTested_multi_iff.2 hG'))

namespace IsMultiOn

variable {k : Type w} [CommRing k] {A : PrOp.Fam.{w} k} {E : Pr.{w, w, w + 1} k}

/-- A functor that is cocontinuous and linear in each member is a functor of all of them. -/
theorem of_isCocontinuousMultilinear {Φ : A.total ⥤ E.carrier}
    (h : IsCocontinuousMultilinear k Φ) : IsMultiOn (fun _ => True) Φ :=
  ⟨PrOp.Fam.Hom.ofMulti Φ h, fun _ => iff_of_true rfl trivial, ⟨Iso.refl _⟩⟩

end IsMultiOn

namespace FamPseudo

open DiskFunctor.PathCocone

variable {k : Type w} [CommRing k] (V : DiskPseudo.{w} k)

/-- The morphisms that cut a union of planes into unions of planes have universal coordinates. -/
def IsFusing : Prop :=
  ∀ (D : DiskFam.{w}) (K : DiskSurf.{w}) (u : D.1 ⟶ (diskSingle K).1)
    (hu : ∀ i, Fam.Hom.index u i = some (0 : Fin 1)),
    (IsCover fun i => slot u (hu i)) → IsUniversalHom ((V.val D (diskSingle K)).obj ⟨u⟩)

variable {V} (hV : V.HasProjections) (hF : V.IsFusing) {W : SurfFam.{w}}
  [∀ l, Small.{w} (W.2 l)] {U : Surface.{w + 1} false} {Φ : W ⟶ surfSingle U}
  (hi : ∀ l, Fam.Hom.index Φ l = some (0 : Fin 1)) (hc : IsCover fun l => slot Φ (hi l))

variable {E : Pr.{w, w, w + 1} k}

include hF in
theorem bijective_unionHom (j : PartTuples W)
    {B B' : (V.obj ((unionReps hi hc).obj j)).total ⥤ E.carrier}
    (h : IsMultiOn (fun _ => True) B) (h' : IsMultiOn (fun _ => True) B') :
    Function.Bijective fun η : B ⟶ B' =>
      Functor.whiskerLeft ((unionRefinement hi hc).homMap V.diskFunctor j) η := by
  obtain ⟨g, hg, ⟨b⟩⟩ := h
  obtain ⟨g', hg', ⟨b'⟩⟩ := h'
  exact bijective_whiskerLeft_congr b b' ((hF _ _ (unionHom hi hc j) (index_unionHom hi hc j)
    (isCover_unionHom hi hc j)).bijective_whiskerLeft_multi g g' (funext fun i =>
      ((hg i).2 trivial).trans ((hg' i).2 trivial).symm))

theorem index_val_of_incl {D : DiskFam.{w}} {K : DiskSurf.{w}} (t : D.1 ⟶ (diskSingle K).1)
    {e : K.1 ⟶ U} {f : D.1 ⟶ surfSingle U} (w : t ≫ Mfld2Op.singleHom e = f)
    (hf : ∀ i, Fam.Hom.index f i = some (0 : Fin 1)) (i : Fin D.1.1) :
    ∃ j, PrOp.Fam.Hom.index ((V.val D (diskSingle K)).obj ⟨t⟩) i = some j ∧ True :=
  ⟨0, (congrFun (V.index_val t) i).trans ((index_comp_singleHom t e i).symm.trans
    ((congrArg (fun g => Fam.Hom.index g i) w).trans (hf i))), trivial⟩

include hV hF hc in
/-- A multilinear functor of the values at the parts, compatible with the cocones, is universal. -/
theorem isUniversal_of_cover (mW : ∀ l, V.Member (W.2 l)) (mU : V.Member U)
    {T : (valueFam mW).total ⥤ mU.value.carrier} (hT : IsCocontinuousMultilinear k T)
    (e : (familyCocone mW).postcomp T ≅ mU.lift.precomp Φ) :
    IsUniversal (piTests fun l => idTests (mW l).value) (idTests mU.value) T := by
  have : Small.{w} U := small_of_surjective
    (f := fun p : Σ l, W.2 l => Hom.toContinuousMap (slot Φ (hi p.1)) p.2) fun y => by
      obtain ⟨l, x, hx⟩ := hc.exists_eq y
      exact ⟨⟨l, x⟩, hx⟩
  let R := unionRefinement hi hc
  let Good {E : Pr.{w, w, w + 1} k} (j : PartTuples W)
      (B : (V.obj ((unionReps hi hc).obj j)).total ⥤ E.carrier) : Prop :=
    IsMultiOn (fun _ => True) B
  have hcomp : ∀ {E : Pr.{w, w, w + 1} k} {i j : PartTuples W}
      (a : ((unionReps hi hc).obj i).1 ⟶ ((unionReps hi hc).obj j).1),
      a ≫ (unionReps hi hc).incl j = (unionReps hi hc).incl i →
        ∀ {B : (V.obj ((unionReps hi hc).obj j)).total ⥤ E.carrier}, Good j B →
          Good i ((V.diskFunctor.map _ ((unionReps hi hc).obj j)).obj ⟨a⟩ ⋙ B) :=
    fun a w _ h => h.comp _ fun i => iff_of_true trivial
      (index_val_of_incl a w (fun i => index_singleHom _ i) i)
  have hT' : IsMultiOn (fun _ => True) T := .of_isCocontinuousMultilinear hT
  have hlin : ∀ {D : Pr.{w, w, w + 1} k} {G : mU.value.carrier ⥤ D.carrier},
      IsTested (idTests mU.value) G → IsCocontinuousMultilinear k (T ⋙ G) := fun hG =>
    (hT'.comp_functor _ (isTested_id_iff.1 hG)).isCocontinuousMultilinear fun _ => trivial
  have hleg : ∀ {D : Pr.{w, w, w + 1} k} {G : mU.value.carrier ⥤ D.carrier},
      IsTested (idTests mU.value) G → ∀ j, Good j ((postcompCocone mU.lift.cocone G).leg
        ((unionReps hi hc).obj j) ((unionReps hi hc).incl j)) := fun hG j =>
    ((mU.isMultiOn _ _).comp_functor _ (isTested_id_iff.1 hG)).congr fun i =>
      iff_of_true (index_singleHom _ i) trivial
  let e' : postcompCocone (familyCocone mW).cocone T ≅ precompCocone mU.lift.cocone Φ :=
    coconeIso e
  refine ⟨fun hG => isTested_multi_iff.2 (hlin hG), fun {D G G'} hG hG' => ⟨fun η η' h => ?_,
    fun τ => ?_⟩, fun {D F} hFt => ?_⟩
  · have key : postcompCoconeMap mU.lift.cocone η = postcompCoconeMap mU.lift.cocone η' :=
      R.map_ext Good (fun j _ _ => bijective_unionHom hF hi hc j) (hleg hG) (hleg hG') fun j =>
        NatTrans.ext (funext fun x => (transferMap_whiskerLeft e' η _ _ x).symm.trans
          ((congrArg (fun t => ((transferMap e' t).app _ _).app x) h).trans
            (transferMap_whiskerLeft e' η' _ _ x)))
    exact member_ext mU hV (isTested_id_iff.1 hG) (isTested_id_iff.1 hG') fun D f x =>
      NatTrans.congr_app (congrArg (fun t : postcompCocone mU.lift.cocone G ⟶
        postcompCocone mU.lift.cocone G' => t.app D f) key) x
  · obtain ⟨m, hm⟩ := R.exists_map (G := postcompCocone mU.lift.cocone G)
      (G' := postcompCocone mU.lift.cocone G') (Good (E := D))
      (fun j _ _ => bijective_unionHom hF hi hc j) hcomp (hleg hG) (hleg hG') (((famReps W).restriction V.diskFunctor D.carrier).map
        (transferMap e' τ))
    obtain ⟨η, rfl⟩ := exists_member_map mU hV (isTested_id_iff.1 hG) (isTested_id_iff.1 hG') m
    refine ⟨η, (bijective_interpret hV mW (hlin hG) (hlin hG')).1
      (NatTrans.ext (funext fun φ => ?_))⟩
    exact app_eq_of_transferMap e' (Functor.whiskerLeft T η)
      ((transferMap_whiskerLeft e' η _ _ _).trans (NatTrans.congr_app (hm (tupleBase φ)) _))
  · have hFm : IsCocontinuousMultilinear k F := isTested_multi_iff.1 hFt
    let ψ := ((famReps W).restriction V.diskFunctor D.carrier).obj
      ((familyCocone mW).postcomp F).cocone
    have hψ : ∀ j, ∃ B, Good j B ∧ Nonempty (R.homMap V.diskFunctor j ⋙ B ≅ ψ.app j) := fun j => by
      obtain ⟨g, hg, ⟨eg⟩⟩ := exists_iso_functor (A := V.obj ((famReps W).obj j))
        (T := valueFam mW) (OperadicNerve.Fam.Hom.index (X := ((famReps W).obj j).1) (Y := W)
          ((famReps W).incl j)) _
        (isMultiOn_familyCocone mW ((famReps W).obj j) ((famReps W).incl j))
      obtain ⟨h, hh, ⟨eh⟩⟩ := ((IsMultiOn.of_isCocontinuousMultilinear hFm).comp g
        fun i => iff_of_true trivial ⟨i, (congrFun hg i).trans
          (congrFun (index_memberwise fun l => (discReps (W.2 l)).incl (j l)) i), trivial⟩).of_iso
            (Functor.isoWhiskerRight eg F)
      have hu := hF _ _ (unionHom hi hc j) (index_unionHom hi hc j) (isCover_unionHom hi hc j)
      obtain ⟨b, hb, ⟨eb⟩⟩ := hu.exists_comp_iso h (fun _ => some (0 : Fin 1)) (funext fun i =>
        ((hh i).2 trivial).trans ((congrArg (fun o => Option.bind o fun _ => some (0 : Fin 1))
          ((congrFun (V.index_val (X := (famReps W).obj j) (Y := diskSingle (unionObj hi hc j))
            (unionHom hi hc j)) i).trans (index_unionHom hi hc j i))).symm))
      exact ⟨PrOp.Fam.Hom.multi b, ⟨b, fun i => iff_of_true (congrFun hb i) trivial,
        ⟨Iso.refl _⟩⟩, ⟨Functor.isoWhiskerRight eb (Pi.eval _ (0 : Fin 1)) ≪≫ eh⟩⟩
    obtain ⟨S, hS, ⟨j₁⟩⟩ := R.exists_cocone (F := V.diskFunctor) (E := D.carrier)
      (fun j (B : (V.obj ((unionReps hi hc).obj j)).total ⥤ D.carrier) =>
        IsMultiOn (fun _ => True) B)
      (fun j _ _ => bijective_unionHom hF hi hc j) hcomp (fun _ _ _ h i => h.of_iso i) ψ hψ
    obtain ⟨G, hG, ⟨j₂⟩⟩ := exists_factor_member mU hV S fun D' f =>
      isMultiOn_of_single S (fun K c => ((hS _).comp ((V.val (diskSingle K) _).obj
        ⟨(unionReps hi hc).toRep (diskSingle K) (Mfld2Op.singleHom c)⟩) fun i => iff_of_true trivial
        (index_val_of_incl _ ((unionReps hi hc).toRep_incl (diskSingle K) (Mfld2Op.singleHom c))
          (fun i => index_singleHom c i) i)).of_iso
            (S.cell _ _ _ ((unionReps hi hc).toRep_incl (diskSingle K)
              (Mfld2Op.singleHom c))).symm) D' f
    let i₁ : (familyCocone mW).postcomp (T ⋙ G) ≅ (mU.lift.postcomp G).precomp Φ :=
      (postcompComp _ _ _).symm ≪≫ postcompMapIso e G ≪≫ (postcompPrecomp mU.lift Φ G).symm
    let i₂ := ((famReps W).restriction V.diskFunctor D.carrier).mapIso
      (coconeIso i₁ ≪≫ precompCoconeIso j₂ Φ) ≪≫ j₁
    obtain ⟨θ, -⟩ := (existsUnique_iso_family hV mW (hlin (isTested_id_iff.2 hG)) hFm
      (V.pathCoconeIso (((famReps W).restriction V.diskFunctor D.carrier).preimageIso
        (X := ((familyCocone mW).postcomp (T ⋙ G)).cocone)
        (Y := ((familyCocone mW).postcomp F).cocone) i₂))).exists
    exact ⟨G, isTested_id_iff.2 hG, ⟨θ⟩⟩

end FamPseudo

end FactorizationHomology.Bridge

end
