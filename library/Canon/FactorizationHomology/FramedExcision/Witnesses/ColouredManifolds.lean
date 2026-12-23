/-
Manifolds with locally constant colours, as an example of a tangential structure.
-/
import Canon.FactorizationHomology.FramedExcision
import Canon.FactorizationHomology.Manifold.Sanity
import Canon.FactorizationHomology.Models.ComponentsKan
import Canon.Lemmas.ComplementaryLemmas.FramingTheory.CoherentNerveInjective
import Canon.Lemmas.ComplementaryLemmas.FramingTheory.DiscreteLocality
import Canon.Lemmas.ChainFactorization.OperadicNerveRightFibration
import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.OperadicNerveFiniteUnions
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveOver

/-!
# Manifolds with colours

A colouring of a manifold with values in a set `S` is a locally constant function to `S`: a framing
for the tangential structure `BTop(n) × S`.  Finitary manifolds with colours, with the embeddings
that keep the colours, form a topological category.  Its operadic nerve, with the functor that
forgets the colours, presents manifolds with framings.

## Main definitions and results

* `FactorizationHomology.ColouredMfld n S`: the topological category of manifolds with colours.
* `FactorizationHomology.ColouredMfld.toMfldOp n S`: the functor that forgets the colours.
* `ComplementaryLemmas.Colours.hasLocalFramings_toMfldOp`: colours of the open balls of a manifold glue.
* `FactorizationHomology.ColouredMfld.isFramingTheory`: it presents manifolds with framings.
* `FactorizationHomology.ColouredMfld.toMfldOp_app_eq_pt_iff`: the framings are the colourings.
* `FactorizationHomology.ColouredMfld.app_of_isPreimageLift`: the framed preimages of a
  collar-gluing have the colours of the manifold.
-/

universe u

open CategoryTheory Set Topology InfinityCat FurtherTheory

noncomputable section

namespace FactorizationHomology

/-- The finitary manifolds of dimension `n`, as a class of manifolds. -/
def goodCoverClass (n : ℕ) : GluedHomology.ManifoldClass.{u} n where
  Mem M _ := IsFinitaryManifold n M
  t2Space h := h.t2Space
  exists_chart h := (GluedHomology.allManifolds_of_isFinitaryManifold _ h).2
  of_homeomorph h e := h.of_homeomorph e
  of_disjoint_cover W ho hd hc h :=
    have := ((GluedHomology.allManifolds n).of_disjoint_cover W ho hd hc fun i =>
      GluedHomology.allManifolds_of_isFinitaryManifold _ (h i)).1
    isFinitaryManifold_of_disjoint_cover W ho hd hc h
  disk := (isFinitaryManifold_euclidean n).of_homeomorph Homeomorph.ulift.symm

variable {n : ℕ}

theorem mem_goodCoverClass (M : Type u) [TopologicalSpace M] (h : IsFinitaryManifold n M) :
    (goodCoverClass.{u} n).Mem M :=
  h

/-- The class of finitary manifolds gives the ∞-category of finitary manifolds. -/
instance isIso_goodCoverIncl :
    IsIso (GluedHomology.goodCoverIncl (mem_goodCoverClass.{u} (n := n))) :=
  GluedHomology.isIso_goodCoverIncl _ fun _ _ h => h

variable (n : ℕ) (S : Type u)

/-- A finitary manifold with a locally constant function to the set `S` of colours. -/
structure ColouredMfld : Type (u + 1) where
  /-- The manifold. -/
  manifold : GluedHomology.Mfld (goodCoverClass.{u} n)
  /-- The colours of its points. -/
  colour : LocallyConstant manifold S

namespace ColouredMfld

variable {n S}

/-- The category of manifolds with colours and of the embeddings that keep the colours. -/
instance instCategory : Category.{u} (ColouredMfld n S) where
  Hom M N := {f : M.manifold ⟶ N.manifold // ∀ x, N.colour (f.1 x) = M.colour x}
  id M := ⟨𝟙 M.manifold, fun _ => rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun x => (g.2 (f.1.1 x)).trans (f.2 x)⟩

instance instTopologicalSpaceHom (M N : ColouredMfld n S) : TopologicalSpace (M ⟶ N) :=
  inferInstanceAs
    (TopologicalSpace {f : M.manifold ⟶ N.manifold // ∀ x, N.colour (f.1 x) = M.colour x})

variable (n S) in
/-- The functor that forgets the colours. -/
def forget : ColouredMfld n S ⥤ GluedHomology.Mfld (goodCoverClass.{u} n) where
  obj M := M.manifold
  map f := f.1

theorem continuous_forget_map (M N : ColouredMfld n S) :
    Continuous fun f : M ⟶ N => (forget n S).map f :=
  continuous_subtype_val

theorem continuous_comp (M N L : ColouredMfld n S) :
    Continuous fun p : (M ⟶ N) × (N ⟶ L) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((GluedHomology.Mfld.continuous_comp _ _ _).comp
    ((continuous_forget_map M N).prodMap (continuous_forget_map N L))) _

/-- Whether an embedding keeps the colours does not change in a continuous family. -/
theorem isClopen_keeps (M N : ColouredMfld n S) :
    IsClopen {f : M.manifold ⟶ N.manifold | ∀ x, N.colour (f.1 x) = M.colour x} := by
  have := IsFinitaryManifold.finite_connectedComponents M.manifold.2
  choose r hr using ConnectedComponents.surjective_coe (α := M.manifold)
  have h : {f : M.manifold ⟶ N.manifold | ∀ x, N.colour (f.1 x) = M.colour x} =
      ⋂ c, (fun f => N.colour (f.1 (r c))) ⁻¹' {M.colour (r c)} := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    refine ⟨fun h c => h _, fun h x => ?_⟩
    have hx : r (x : ConnectedComponents M.manifold) ∈ connectedComponent x :=
      ConnectedComponents.coe_eq_coe'.1 (hr _)
    have key : ∀ {c : M.manifold → S}, IsLocallyConstant c → c x = c (r x) := fun hc =>
      hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hx
    exact (key (N.colour.isLocallyConstant.comp_continuous f.1.continuous)).trans
      ((h _).trans (key M.colour.isLocallyConstant).symm)
  rw [h]
  refine isClopen_iInter_of_finite fun c => IsLocallyConstant.isClopen_fiber ?_ _
  exact N.colour.isLocallyConstant.comp_continuous ((continuous_eval_const _).comp
    (GluedHomology.Mfld.continuous_val _ _))

/-- Colours form a discrete structure that restricts. -/
theorem forgetsDiscrete_forget : ChainFactorization.ForgetsDiscrete (forget n S) where
  isOpenEmbedding M N := (isClopen_keeps M N).isOpen.isOpenEmbedding_subtypeVal
  isClosed_range M N := by
    have h := (isClopen_keeps M N).isClosed
    rw [← Subtype.range_coe_subtype] at h
    exact h
  exists_lift N M f := ⟨⟨M, N.colour.comap f.1⟩, ⟨f, fun _ => rfl⟩, rfl⟩
  of_comp {M N L} g f h e := ⟨⟨g, fun x => by
    refine (f.2 (g.1 x)).symm.trans (Eq.trans ?_ (h.2 x))
    exact congrArg (fun k : M.manifold ⟶ L.manifold => L.colour (k.1 x)) e.symm⟩, rfl⟩

/-- Finitely many manifolds with colours have a disjoint union, which is one of manifolds. -/
theorem exists_isDisjointUnion (ι : Type) [Finite ι] (M : ι → ColouredMfld n S) :
    ∃ (L : ColouredMfld n S) (inc : ∀ i, M i ⟶ L),
      IsDisjointUnion (forget n S ⋙ GluedHomology.Mfld.forget _) M L inc ∧
        IsDisjointUnion (GluedHomology.Mfld.forget _) (fun i => (forget n S).obj (M i))
          ((forget n S).obj L) fun i => (forget n S).map (inc i) := by
  obtain ⟨L, inc, -, hL⟩ := InfinityCat.exists_isDisjointUnion
    (U := GluedHomology.Mfld.forget (goodCoverClass.{u} n)) GluedHomology.Mfld.continuous_comp
    (fun _ => True) (let ⟨S₀, _, h, hu⟩ := GluedHomology.Mfld.exists_empty _; ⟨S₀, trivial, h, hu⟩)
    (fun A B _ _ => let ⟨L, inl, inr, h⟩ := GluedHomology.Mfld.exists_sum A B
      ⟨L, inl, inr, trivial, h⟩) ι (fun i => (M i).manifold) fun _ => trivial
  obtain ⟨hinj, hd, hc, hemb, hex⟩ := id hL
  choose i y hy using fun x : L => mem_iUnion.1 (hc.symm ▸ mem_univ x :
    x ∈ ⋃ i, range ((GluedHomology.Mfld.forget _).map (inc i)))
  have key {j k : ι} {a : (M j).manifold} {b : (M k).manifold} (h : (inc j).1 a = (inc k).1 b) :
      (M j).colour a = (M k).colour b := by
    obtain rfl : j = k := by
      by_contra hjk
      exact disjoint_left.1 (hd hjk) ⟨a, rfl⟩ ⟨b, h.symm⟩
    exact congrArg _ ((inc j).2.injective h)
  let c : LocallyConstant L S := ⟨fun x => (M (i x)).colour (y x), fun s => by
    have h : (fun x => (M (i x)).colour (y x)) ⁻¹' s =
        ⋃ j, (inc j).1 '' ((M j).colour ⁻¹' s) := by
      ext x
      refine ⟨fun h => mem_iUnion.2 ⟨i x, y x, h, hy x⟩, fun h => ?_⟩
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 h
      exact (congrArg (· ∈ s) (key (hy ((inc j).1 z)))).mpr hz
    rw [h]
    exact isOpen_iUnion fun j => (GluedHomology.Mfld.Hom.isOpenEmbedding (inc j)).isOpenMap _
      ((M j).colour.isLocallyConstant s)⟩
  refine ⟨⟨L, c⟩, fun j => ⟨inc j, fun z => key (hy _)⟩,
    ⟨hinj, hd, hc, fun N => ?_, fun N f hf hfd => ?_⟩, hL⟩
  · exact .of_comp (continuous_pi fun j => (continuous_comp _ _ _).comp
      (continuous_const.prodMk continuous_id))
      (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
      ((hemb N.manifold).comp .subtypeVal)
  · obtain ⟨h, hh⟩ := hex N.manifold (fun j => (f j).1) hf hfd
    refine ⟨⟨h, fun x => ?_⟩, fun j => Subtype.ext (hh j)⟩
    refine Eq.trans (congrArg N.colour ?_) ((f (i x)).2 (y x))
    exact (congrArg h.1 (hy x)).symm.trans (congrArg (fun k => k.1 (y x)) (hh (i x)))

variable (n S) in
/-- The ∞-category of finite families of manifolds with colours. -/
abbrev Op : SSet.{u + 1} :=
  OperadicNerve (forget n S ⋙ GluedHomology.Mfld.forget _) continuous_comp

variable (n S) in
/-- The structure map to pointed finite sets, which records disjoint unions. -/
abbrev proj : Op n S ⟶ NFin.{u + 1} :=
  OperadicNerve.proj _ _

variable (n S) in
/-- The functor that forgets the colours, to the manifolds of the class of finitary ones. -/
abbrev toClassOp : Op n S ⟶ GluedHomology.MfldOp (goodCoverClass.{u} n) :=
  ChainFactorization.operadicNerveMap (ChainFactorization.keepsDisjoint_comp (forget n S) _)
    continuous_forget_map

variable (n S) in
/-- The functor that forgets the colours. -/
def toMfldOp : Op n S ⟶ MfldOp.{u} n :=
  toClassOp n S ≫ inv (GluedHomology.goodCoverIncl mem_goodCoverClass)

theorem toMfldOp_comp_goodCoverIncl :
    toMfldOp n S ≫ GluedHomology.goodCoverIncl mem_goodCoverClass = toClassOp n S := by
  rw [toMfldOp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Manifolds with colours form a symmetric monoidal ∞-category. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal (proj n S) :=
  OperadicNerve.isSymmetricMonoidal_of_exists_isDisjointUnion fun ι _ M =>
    let ⟨L, inc, h, _⟩ := exists_isDisjointUnion ι M
    ⟨L, inc, h⟩

/-- Forgetting the colours is a symmetric monoidal functor. -/
theorem isSymMonFunctor_toMfldOp :
    IsSymMonFunctor (proj n S) (MfldOp.proj.{u} n) (toMfldOp n S) := by
  have h₁ : IsSymMonFunctor (proj n S) (GluedHomology.MfldOp.proj _) (toClassOp n S) :=
    ChainFactorization.isSymMonFunctor_operadicNerveMap _ _ exists_isDisjointUnion
  have h₂ := ChainFactorization.isSymMonFunctor_iso_over
    (asIso (GluedHomology.goodCoverIncl mem_goodCoverClass)).symm
    (p := GluedHomology.MfldOp.proj _) (q := MfldOp.proj.{u} n) (by
      rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, GluedHomology.goodCoverIncl_comp_proj])
  exact ⟨(Category.assoc _ _ _).trans ((congrArg _ h₂.1).trans h₁.1),
    fun e he => h₂.2 _ (h₁.2 e he)⟩

/-- **The framings of a manifold are its colourings.** -/
theorem toMfldOp_app_eq_pt_iff {x : (Op n S).obj (.op (.mk 0))} {M : Mfld.{u} n} :
    (toMfldOp n S).app _ x = MfldOp.pt M ↔
      ∃ c : LocallyConstant M S, x = OperadicNerve.pt _ _ ⟨⟨M.1, M.2⟩, c⟩ := by
  have hinj : Function.Injective
      ((GluedHomology.goodCoverIncl (mem_goodCoverClass.{u} (n := n))).app (.op (.mk 0))) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  have hpt : (GluedHomology.goodCoverIncl (mem_goodCoverClass.{u} (n := n))).app _ (MfldOp.pt M) =
      GluedHomology.MfldOp.pt ⟨M.1, M.2⟩ := CoherentNerve.vertex_ext rfl
  have hx : (GluedHomology.goodCoverIncl (mem_goodCoverClass.{u} (n := n))).app _
      ((toMfldOp n S).app _ x) = (toClassOp n S).app _ x :=
    congrArg (fun φ => φ.app _ x) toMfldOp_comp_goodCoverIncl
  rw [← hinj.eq_iff, hpt, hx]
  constructor
  · intro h
    obtain ⟨k, X, hk⟩ : ∃ (k : ℕ) (X : Fin k → ColouredMfld n S),
      OperadicNerve.family x = ⟨k, X⟩ := ⟨_, _, rfl⟩
    have h' := (congrArg (ChainFactorization.familyObj (hC' := GluedHomology.Mfld.continuous_comp)
      (U' := GluedHomology.Mfld.forget _) (forget n S)) hk).symm.trans
        (congrArg OperadicNerve.family h)
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
    have h₀ : (X 0).manifold = ⟨M.1, M.2⟩ := congrFun (eq_of_heq h') 0
    obtain ⟨N, c, hN⟩ : ∃ N c, X 0 = ⟨N, c⟩ := ⟨_, _, rfl⟩
    obtain rfl : N = ⟨M.1, M.2⟩ := (congrArg manifold hN).symm.trans h₀
    exact ⟨c, CoherentNerve.vertex_ext (hk.trans (congrArg (Sigma.mk 1)
      (funext fun i => (congrArg X (Subsingleton.elim i 0)).trans hN)))⟩
  · rintro ⟨c, rfl⟩
    exact CoherentNerve.vertex_ext rfl

/-- Whether a point of a manifold has the colour `s`, as a functor to truth values. -/
def hasColour (s : S) : Op n S ⟶ nerve PropFam.{u + 1} :=
  OperadicNerve.ofInvariant (fun M => ∃ x, M.colour x = s) fun _ _ f ⟨x, hx⟩ =>
    ⟨f.1.1 x, (f.2 x).trans hx⟩

/-- A disjoint union has a point of colour `s` when one of its parts has one. -/
theorem isSymMonFunctor_hasColour (s : S) :
    IsSymMonFunctor (proj n S) PropFam.proj.{u + 1} (hasColour s) :=
  OperadicNerve.isSymMonFunctor_ofInvariant fun ι _ M => by
    obtain ⟨L, inc, h, -⟩ := exists_isDisjointUnion ι M
    refine ⟨L, inc, h, fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (h.2.2.1.symm ▸ mem_univ x)
    exact ⟨i, y, ((inc i).2 y).symm.trans hx⟩

/-- The colours of the source of an embedding that keeps colours are those of its image. -/
theorem eq_of_forget_eq {N M : ColouredMfld n S} (g : N ⟶ M)
    {A : GluedHomology.Mfld (goodCoverClass.{u} n)} (a : A ⟶ M.manifold)
    (h : (⟨N.manifold, g.1⟩ : Σ W, W ⟶ M.manifold) = ⟨A, a⟩) : N = ⟨A, M.colour.comap a.1⟩ := by
  obtain ⟨N, c⟩ := N
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq h
  exact congrArg (mk N) (LocallyConstant.ext fun x => (g.2 x).symm)

end ColouredMfld

end FactorizationHomology

namespace ComplementaryLemmas.Colours

open FactorizationHomology FactorizationHomology.ColouredMfld
open SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ} {S : Type u}

theorem injective_points ⦃A B : ColouredMfld n S⦄ (g : A ⟶ B) :
    Function.Injective ((forget n S ⋙ GluedHomology.Mfld.forget _).map g) :=
  g.1.2.injective

/-- An edge that ends at a manifold with colours and lies over an embedding starts at the source of
the embedding with the restricted colours. -/
theorem val_δ_one_eq_pt {M : Mfld.{u} n} {c : LocallyConstant M S}
    (ε : (underlying (proj n S) : SSet.{u + 1}) _⦋1⦌)
    (h₀ : ((underlying (proj n S) : SSet.{u + 1}).δ 0 ε).1 = OperadicNerve.pt _ _ ⟨⟨M.1, M.2⟩, c⟩)
    {A : Mfld.{u} n} (a : A ⟶ M)
    (h : (toMfldOp n S).app _ ε.1 = (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ a)) :
    ((underlying (proj n S) : SSet.{u + 1}).δ 1 ε).1 =
      OperadicNerve.pt _ _ ⟨⟨A.1, A.2⟩, c.comap a.1⟩ := by
  have hinj' : ∀ ⦃A B : GluedHomology.Mfld (goodCoverClass.{u} n)⦄ (g : A ⟶ B),
      Function.Injective ((GluedHomology.Mfld.forget _).map g) :=
    fun _ _ => GluedHomology.Mfld.injective_forget_map
  obtain ⟨N, g, hg⟩ := OperadicNerve.exists_eq_ofNerveUnderlying_app_mk₁ injective_points ε
    ⟨⟨M.1, M.2⟩, c⟩ h₀
  have h₁ : (toClassOp n S).app _ ε.1 = OperadicNerve.edge
      ((OperadicNerve.Fam.single (hC := GluedHomology.Mfld.continuous_comp) hinj').map g.1) := by
    rw [hg, OperadicNerve.ofNerveUnderlying_app_mk₁]
    exact ChainFactorization.operadicNerveMap_app_edge_single hinj' g
  have h₃ := h₁.symm.trans ((congrArg (fun φ => φ.app (op ⦋1⦌) ε.1)
    toMfldOp_comp_goodCoverIncl.symm).trans ((congrArg
      ((GluedHomology.goodCoverIncl mem_goodCoverClass).app (op ⦋1⦌)) h).trans
        (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ a))
          (GluedHomology.ofNerve_comp_goodCoverIncl (mem_goodCoverClass.{u} (n := n))))))
  refine (congrArg (fun ε => ((underlying (proj n S) : SSet.{u + 1}).δ 1 ε).1) hg).trans
    ((OperadicNerve.val_δ_one_ofNerveUnderlying_app_mk₁ injective_points g).trans (congrArg _ ?_))
  exact eq_of_forget_eq g _ (ChainFactorization.eq_of_edge_single_eq hinj'
    (h₃.trans ((congrArg ((GluedHomology.MfldOp.ofNerve _).app (op ⦋1⦌))
      (nerveMap_app_mk₁ _ _)).trans (congrArg ((CoherentNerve.ofNerve _).app _)
        (nerveMap_app_mk₁ _ _)))))

variable (n S) in
/-- The functor that forgets the colours, on single manifolds. -/
abbrev forgetSingle : (underlying (proj n S) : SSet.{u + 1}) ⟶ underlying (MfldOp.proj.{u} n) :=
  IsFramingTheory.forget n (proj n S) (toMfldOp n S) isSymMonFunctor_toMfldOp.1

/-- Colours are a discrete datum. -/
theorem hasDiscreteFibres_forgetSingle : ComplementaryLemmas.HasDiscreteFibres (forgetSingle n S) where
  hom_ext K f f' h hv := by
    rw [← cancel_mono (underlying (proj n S)).ι]
    refine ComplementaryLemmas.hom_ext_of_mapOfEnriched _ (fun X Y d p p' h => ?_)
      (?_ : (f ≫ (underlying (proj n S)).ι) ≫ toClassOp n S =
        (f' ≫ (underlying (proj n S)).ι) ≫ toClassOp n S) fun s => congrArg Subtype.val (hv s)
    · exact OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun t =>
        ChainFactorization.injective_families_map (hC' := GluedHomology.Mfld.continuous_comp)
          forgetsDiscrete_forget (congrArg (fun x => OperadicNerve.Fam.simplexMap x t) h))
    · rw [← toMfldOp_comp_goodCoverIncl, Category.assoc, Category.assoc]
      exact congrArg (· ≫ (underlying (MfldOp.proj.{u} n)).ι ≫ GluedHomology.goodCoverIncl _) h
  δ_one_eq_δ_zero e b h := by
    obtain ⟨⟨M, c⟩, hM⟩ := ChainFactorization.exists_eq_pt
      ((underlying (proj n S) : SSet.{u + 1}).δ 0 e)
    let M' : Mfld.{u} n := ⟨M.1, M.2⟩
    have hb : b.1 = MfldOp.pt M' := by
      have h' : b = (forgetSingle n S).app _ ((underlying (proj n S) : SSet.{u + 1}).δ 0 e) := by
        rw [SSet.δ_naturality_apply, h]
        exact (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) b).symm
      exact (congrArg Subtype.val h').trans ((congrArg ((toMfldOp n S).app _) hM).trans
        (toMfldOp_app_eq_pt_iff.2 ⟨c, rfl⟩))
    have he := val_δ_one_eq_pt (M := M') (c := c) e hM (𝟙 M') (by
      refine (congrArg Subtype.val h).trans ((congrArg ((MfldOp n).σ 0) hb).trans ?_)
      refine (SSet.σ_naturality_apply (MfldOp.ofNerve n) 0 (nerveEquiv.symm M')).symm.trans ?_
      exact congrArg ((MfldOp.ofNerve n).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq _))
    exact Subtype.ext (he.trans hM.symm)

/-- The manifolds embedded in a manifold with colours, with the restricted colours. -/
def embedded {M : Mfld.{u} n} (c : LocallyConstant M S) : Over M ⥤ ColouredMfld n S where
  obj U := ⟨(GluedHomology.ofGoodCover mem_goodCoverClass).obj U.left, c.comap U.hom.1⟩
  map a := ⟨(GluedHomology.ofGoodCover mem_goodCoverClass).map a.left, fun x =>
    congrArg (fun f => c (f.1 x)) (Over.w a)⟩

/-- A chain of embeddings keeps its manifolds when the colours are forgotten. -/
theorem ofNerveUnderlying_comp_toClassOp :
    (OperadicNerve.ofNerveUnderlying (injective_points (n := n) (S := S)) ≫
      (underlying (proj n S)).ι) ≫ toClassOp n S =
        nerveMap (forget n S) ≫ GluedHomology.MfldOp.ofNerve (goodCoverClass.{u} n) := by
  have h := CoherentNerve.ofNerve_comp_mapOfEnriched (ChainFactorization.familyEnrichedFunctor
    (hC := continuous_comp) (hC' := GluedHomology.Mfld.continuous_comp)
    (ChainFactorization.keepsDisjoint_comp (forget n S) (GluedHomology.Mfld.forget _))
    continuous_forget_map)
  have hs : OperadicNerve.Fam.single (hC := continuous_comp) (injective_points (n := n) (S := S)) ⋙
      CoherentNerve.underlying (ChainFactorization.familyEnrichedFunctor
        (hC' := GluedHomology.Mfld.continuous_comp) (ChainFactorization.keepsDisjoint_comp
          (forget n S) (GluedHomology.Mfld.forget _)) continuous_forget_map) =
      forget n S ⋙ OperadicNerve.Fam.single fun _ _ => GluedHomology.Mfld.injective_forget_map :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
      (ChainFactorization.underlying_familyEnrichedFunctor_map _ _ _)
  exact (Category.assoc _ _ _).trans ((congrArg (nerveMap (OperadicNerve.Fam.single
    injective_points) ≫ ·) h).trans (congrArg (nerveMap · ≫ CoherentNerve.ofNerve _) hs))

/-- They are framed as submanifolds. -/
theorem nerveMap_embedded_comp_forgetSingle {M : Mfld.{u} n} (c : LocallyConstant M S) :
    (nerveMap (embedded c) ≫ OperadicNerve.ofNerveUnderlying injective_points) ≫ forgetSingle n S =
      ComplementaryLemmas.embeddedManifolds n M := by
  rw [← cancel_mono ((underlying (MfldOp.proj.{u} n)).ι ≫
    GluedHomology.goodCoverIncl (mem_goodCoverClass.{u} (n := n)))]
  have h₁ := congrArg (nerveMap (embedded c) ≫ ·)
    (ofNerveUnderlying_comp_toClassOp (n := n) (S := S))
  have h₂ := congrArg (nerveMap (Over.forget M) ≫ ·)
    (GluedHomology.ofNerve_comp_goodCoverIncl (mem_goodCoverClass.{u} (n := n)))
  rw [← toMfldOp_comp_goodCoverIncl] at h₁
  exact h₁.trans h₂.symm

/-- Forgetting the colours is a right fibration. -/
theorem isRightFibration_forgetSingle : InfinityCat.IsRightFibration (forgetSingle n S) := by
  refine ChainFactorization.isRightFibration_of_comp (hcont := continuous_forget_map)
    forgetsDiscrete_forget (fun _ _ f => GluedHomology.Mfld.injective_forget_map f)
    (r := (underlying (MfldOp.proj.{u} n)).ι ≫ GluedHomology.goodCoverIncl mem_goodCoverClass) ?_
    (congrArg ((underlying (proj n S)).ι ≫ ·) toMfldOp_comp_goodCoverIncl)
  rw [Category.assoc, GluedHomology.goodCoverIncl_comp_proj]
  exact fibre_ι_comp _ _

/-- A manifold with colours is determined by its vertex. -/
theorem colour_eq_of_pt_eq {M : Mfld.{u} n} {c c' : LocallyConstant M S}
    (h : OperadicNerve.pt (forget n S ⋙ GluedHomology.Mfld.forget _) continuous_comp
        ⟨⟨M.1, M.2⟩, c⟩ = OperadicNerve.pt _ _ ⟨⟨M.1, M.2⟩, c'⟩) : c = c' := by
  have h' : (⟨⟨M.1, M.2⟩, c⟩ : ColouredMfld n S) = ⟨⟨M.1, M.2⟩, c'⟩ :=
    congrFun (eq_of_heq (Sigma.mk.inj (OperadicNerve.vertex_injective h)).2) 0
  exact eq_of_heq (ColouredMfld.mk.inj h').2

/-- A lift to manifolds with colours of a diagram of manifolds embedded in `M` gives colours to
these manifolds, and the embeddings keep them. -/
theorem exists_colours {M : Mfld.{u} n} {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ Over M)
    (f : nerve J ⟶ (underlying (proj n S) : SSet.{u + 1}))
    (hf : f ≫ forgetSingle n S = nerveMap F ≫ ComplementaryLemmas.embeddedManifolds n M) :
    ∃ c : ∀ j, LocallyConstant (F.obj j).left S,
      (∀ j, (f.app (op ⦋0⦌) (nerveEquiv.symm j)).1 =
        OperadicNerve.pt _ _ ⟨⟨(F.obj j).left.1, (F.obj j).left.2⟩, c j⟩) ∧
      ∀ ⦃i j⦄ (a : i ⟶ j), c i = (c j).comap (F.map a).left.1 := by
  have hF (j : J) : (nerveMap (Over.forget M)).app (op ⦋0⦌)
      ((nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm j)) = nerveEquiv.symm (F.obj j).left :=
    ComposableArrows.ext₀ rfl
  have hc (j : J) : ∃ c : LocallyConstant (F.obj j).left S,
      (f.app (op ⦋0⦌) (nerveEquiv.symm j)).1 =
        OperadicNerve.pt _ _ ⟨⟨(F.obj j).left.1, (F.obj j).left.2⟩, c⟩ :=
    toMfldOp_app_eq_pt_iff.1 ((congrArg (fun φ => (φ.app (op ⦋0⦌) (nerveEquiv.symm j)).1) hf).trans
      (congrArg ((MfldOp.ofNerve n).app (op ⦋0⦌)) (hF j)))
  choose c hc using hc
  refine ⟨c, hc, fun i j a => colour_eq_of_pt_eq ((hc i).symm.trans ?_)⟩
  have h₀ : (nerve J).δ 0 (ComposableArrows.mk₁ a) = nerveEquiv.symm j :=
    ComposableArrows.ext₀ rfl
  have h₁ : (nerve J).δ 1 (ComposableArrows.mk₁ a) = nerveEquiv.symm i :=
    ComposableArrows.ext₀ rfl
  have h := val_δ_one_eq_pt (M := (F.obj j).left) (c := c j)
    (f.app (op ⦋1⦌) (ComposableArrows.mk₁ a))
    ((congrArg Subtype.val ((SSet.δ_naturality_apply f 0 _).symm.trans
      (congrArg (f.app (op ⦋0⦌)) h₀))).trans (hc j)) (F.map a).left
    ((congrArg (fun φ => (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ a)).1) hf).trans
      (congrArg ((MfldOp.ofNerve n).app (op ⦋1⦌)) ((congrArg ((nerveMap (Over.forget M)).app _)
        (nerveMap_app_mk₁ F a)).trans (nerveMap_app_mk₁ _ _))))
  exact (congrArg Subtype.val ((congrArg (f.app (op ⦋0⦌)) h₁.symm).trans
    (SSet.δ_naturality_apply f 1 _))).trans h

/-- Euclidean space embedded in `M`, as an open ball of `M`. -/
abbrev ball {M : Mfld.{u} n} (φ : Mfld.euclidean.{u} n ⟶ M) :
    (ComplementaryLemmas.openBalls n M).FullSubcategory :=
  ⟨Over.mk φ, ⟨Homeomorph.ulift⟩⟩

/-- **Colours are local.** Colours of the open balls of a manifold that agree where one ball lies in
another are the restrictions of exactly one colouring of the manifold. -/
theorem hasLocalFramings_toMfldOp :
    ComplementaryLemmas.HasLocalFramings n (proj n S) (toMfldOp n S) isSymMonFunctor_toMfldOp.1 := by
  intro M
  have hι (B : (ComplementaryLemmas.openBalls n M).FullSubcategory) :
      (nerveMap (ComplementaryLemmas.openBalls n M).ι).app (op ⦋0⦌) (nerveEquiv.symm B) =
        nerveEquiv.symm B.obj := ComposableArrows.ext₀ rfl
  refine hasDiscreteFibres_forgetSingle.isLocalAlong isRightFibration_forgetSingle _
    (fun f f' hf hf' h => hasDiscreteFibres_forgetSingle.hom_ext (hf.trans hf'.symm) fun U => ?_)
    fun f hf => ?_
  · -- two colourings that agree on the balls agree
    obtain ⟨c, hc, hcc⟩ := exists_colours (𝟭 (Over M)) f hf
    obtain ⟨c', hc', hcc'⟩ := exists_colours (𝟭 (Over M)) f' hf'
    obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective U
    have hU : c U = c' U := LocallyConstant.ext fun x => by
      obtain ⟨φ, v, rfl⟩ := Mfld.exists_hom_euclidean_apply_eq U.left x
      have h' := congrArg (fun k => (k.app (op ⦋0⦌) (nerveEquiv.symm (ball (φ ≫ U.hom)))).1) h
      have key : c (Over.mk (φ ≫ U.hom)) = c' (Over.mk (φ ≫ U.hom)) := colour_eq_of_pt_eq
        ((hc _).symm.trans (((congrArg (fun x => (f.app _ x).1) (hι _).symm).trans (h'.trans
          (congrArg (fun x => (f'.app _ x).1) (hι (ball (φ ≫ U.hom)))))).trans (hc' _)))
      rw [hcc (Over.homMk φ : Over.mk (φ ≫ U.hom) ⟶ U),
        hcc' (Over.homMk φ : Over.mk (φ ≫ U.hom) ⟶ U)] at key
      exact DFunLike.congr_fun key v
    exact Subtype.ext ((hc U).trans (Eq.trans (by rw [hU]) (hc' U).symm))
  · -- colours of the balls glue
    obtain ⟨c, hc, hcc⟩ := exists_colours (ComplementaryLemmas.openBalls n M).ι f hf
    have : ConnectedSpace (Mfld.euclidean.{u} n) :=
      Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
    have hconst (g : LocallyConstant (Mfld.euclidean.{u} n) S) (v w) : g v = g w :=
      g.isLocallyConstant.apply_eq_of_preconnectedSpace v w
    have hball (B : (ComplementaryLemmas.openBalls n M).FullSubcategory)
        (φ : Mfld.euclidean.{u} n ⟶ B.obj.left) : c (ball (φ ≫ B.obj.hom)) = (c B).comap φ.1 :=
      hcc (ObjectProperty.homMk (Over.homMk φ) : ball (φ ≫ B.obj.hom) ⟶ B)
    obtain ⟨k, hk, -⟩ := Mfld.existsUnique_connectedComponents_desc M
      (fun φ => c (ball φ) (ULift.up 0)) fun j φ =>
        (DFunLike.congr_fun (hball (ball φ) j) _).trans (hconst (c (ball φ)) _ _)
    have hk' : IsLocallyConstant fun x : M => k (ConnectedComponents.mk x) := by
      refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
      obtain ⟨V, hx, ⟨e⟩⟩ := M.2.exists_chart x
      have : ConnectedSpace V := e.symm.surjective.connectedSpace e.symm.continuous
      exact ⟨V, V.isOpen, hx, fun y hy => congrArg k (ConnectedComponents.coe_eq_coe'.2
        ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponent hx hy))⟩
    let C : LocallyConstant M S := ⟨_, hk'⟩
    have hC (B : (ComplementaryLemmas.openBalls n M).FullSubcategory) : C.comap B.obj.hom.1 = c B :=
      LocallyConstant.ext fun x => by
        obtain ⟨φ, v, rfl⟩ := Mfld.exists_hom_euclidean_apply_eq B.obj.left x
        exact (hk (φ ≫ B.obj.hom) v).trans ((hconst _ _ v).trans
          (DFunLike.congr_fun (hball B φ) v))
    refine ⟨_, nerveMap_embedded_comp_forgetSingle C, hasDiscreteFibres_forgetSingle.hom_ext
      (Eq.trans ?_ hf.symm) fun B => ?_⟩
    · exact congrArg (nerveMap (ComplementaryLemmas.openBalls n M).ι ≫ ·)
        (nerveMap_embedded_comp_forgetSingle C)
    · obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective B
      have hB : (embedded C).obj B.obj = ⟨⟨B.obj.left.1, B.obj.left.2⟩, c B⟩ := congrArg _ (hC B)
      exact Subtype.ext ((CoherentNerve.vertex_ext rfl : _ =
        OperadicNerve.pt _ _ ((embedded C).obj B.obj)).trans ((congrArg _ hB).trans (hc B).symm))

end ComplementaryLemmas.Colours

namespace FactorizationHomology.ColouredMfld

open ComplementaryLemmas.Colours SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ} {S : Type u}

/-- **Manifolds with colours are manifolds with framings.** -/
theorem isFramingTheory : IsFramingTheory n (proj n S) (toMfldOp n S) :=
  ⟨inferInstance, isSymMonFunctor_toMfldOp, isRightFibration_forgetSingle,
    hasLocalFramings_toMfldOp⟩

/-- **The framed preimages of a collar-gluing have the colours of the manifold.** -/
theorem app_of_isPreimageLift {M : Mfld.{u} n} {c : LocallyConstant M S} {f : C(M, ℝ)}
    {L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ Op n S}
    (hL : IsFramingTheory.IsPreimageLift n (toMfldOp n S)
      (OperadicNerve.pt _ _ ⟨⟨M.1, M.2⟩, c⟩) f L) (X : IsExcisive.DiscLikeIndex n f) :
    (ι₀ ≫ L).app (op ⦋0⦌) (nerveEquiv.symm X) = OperadicNerve.pt _ _
      ⟨⟨TopCat.of (f ⁻¹' X.down.1), X.down.2.2⟩,
        c.comap ⟨Subtype.val, continuous_subtype_val⟩⟩ := by
  let k : (nerve (IsExcisive.DiscLikeIndex n f)) _⦋0⦌ := nerveEquiv.symm X
  have hp : L ≫ proj n S = SSet.const (NFin.pt 1) := by
    rw [← isSymMonFunctor_toMfldOp.1, ← Category.assoc, hL.1, Category.assoc,
      MfldOp.ofNerve_comp_proj, comp_const]
  let L' : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying (proj n S) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift L (range_le_fibre _ _ _ hp)
  let ε := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ L')
  -- the edge of `L` at `X` lies over the inclusion of the preimage
  exact (congrArg Subtype.val (δ_one_component L' k)).symm.trans (val_δ_one_eq_pt ε
    ((congrArg Subtype.val (δ_zero_component L' k)).trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) k) hL.2).trans (InfinityCat.const_app_vertex _ _)))
    ((IsExcisive.preimageCocone n f).ι.app X)
    ((congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) hL.1).trans
      (congrArg ((MfldOp.ofNerve n).app (op ⦋1⦌)) (component_nerveHomotopy _ X))))

end FactorizationHomology.ColouredMfld
