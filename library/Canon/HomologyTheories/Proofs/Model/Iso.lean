/-
The ∞-category of families of finitary manifolds as an operadic nerve.
-/
import Canon.HomologyTheories.Proofs.Model.Category
import Canon.HomologyTheories.Proofs.Model.CoherentNerveFullyFaithful
import Canon.HomologyTheories.Proofs.Model.FamilyHom
import Canon.Lemmas.FactorizationHomology.MfldOperad

/-!
# `MfldOp n` as an operadic nerve

The topological category of finite families of finitary manifolds behind `MfldOp n` is
isomorphic to the category of operators of the topological category `MfldCat n`: a morphism of
families is given by its members, which are embeddings with disjoint images, and the space of
morphisms has the topology of a space of tuples of embeddings.

* `HomologyTheories.toFam n`: the functor that sends a morphism of families to its members.
* `HomologyTheories.homHomeomorph X Y`: its homeomorphisms of spaces of morphisms.
* `HomologyTheories.operadicIso n`: the isomorphism of `MfldOp n` with the operadic nerve of
  `MfldCat n`; it commutes with the maps to the nerve of pointed finite sets
  (`HomologyTheories.operadicIso_hom_comp_proj`) and with the families of the vertices.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Topology FactorizationHomology
open FactorizationHomology.MfldOp.Fam (memberMap)

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- The category of operators of the topological category of finitary `n`-manifolds. -/
abbrev FamCat (n : ℕ) : Type (u + 1) :=
  InfinityCat.OperadicNerve.Fam (MfldCat.forget.{u} n) MfldCat.continuous_comp

/-- The family of objects of `MfldCat n` given by a family of manifolds. -/
abbrev famObj (X : MfldOp.Fam.{u} n) : FamCat.{u} n :=
  ⟨X.1, X.2⟩

/-- The components `F` are the members of the morphism of families `f`: they have the index map
of `f` and, on every kept member, the values of `f`. -/
def IsMembers {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) (F : famObj X ⟶ famObj Y) : Prop :=
  InfinityCat.OperadicNerve.Fam.Hom.index F = f.1.1 ∧
    ∀ i j g, F.1 i = Sum.inr ⟨j, g⟩ → ∀ x, f.1.2 (memberMap X i x) = memberMap Y j (g.1 x)

/-- A component of a morphism of families of objects with index `j` is an embedding into the
`j`-th member. -/
theorem exists_eq_inr {X Y : FamCat.{u} n} {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1}
    (h : InfinityCat.OperadicNerve.Fam.Hom.index F i = some j) :
    ∃ g, F.1 i = Sum.inr ⟨j, g⟩ := by
  simp only [InfinityCat.OperadicNerve.Fam.Hom.index] at h
  rcases hF : F.1 i with c | ⟨j', g⟩
  · simp [hF] at h
  · obtain rfl : j' = j := by simpa [hF] using h
    exact ⟨g, rfl⟩

/-- A component of a morphism of families of objects without an index discards the member. -/
theorem eq_inl_of_index_eq_none {X Y : FamCat.{u} n} {F : X ⟶ Y} {i : Fin X.1}
    (h : InfinityCat.OperadicNerve.Fam.Hom.index F i = none) :
    F.1 i = Sum.inl PUnit.unit := by
  simp only [InfinityCat.OperadicNerve.Fam.Hom.index] at h
  rcases hF : F.1 i with c | ⟨j', g⟩
  · rfl
  · simp [hF] at h

/-- The index of a component that keeps a member. -/
theorem index_eq_some {X Y : FamCat.{u} n} {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1}
    {g : X.2 i ⟶ Y.2 j} (h : F.1 i = Sum.inr ⟨j, g⟩) :
    InfinityCat.OperadicNerve.Fam.Hom.index F i = some j := by
  simp [InfinityCat.OperadicNerve.Fam.Hom.index, h]

/-- A morphism of families has members. -/
theorem exists_isMembers {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) : ∃ F, IsMembers f F := by
  have key : ∀ i, ∃ c : InfinityCat.OperadicNerve.Fam.Component (famObj X) (famObj Y) i,
      Sum.elim (fun _ => none) (fun p => some p.1) c = f.1.1 i ∧
        ∀ j g, c = Sum.inr ⟨j, g⟩ → ∀ x, f.1.2 (memberMap X i x) = memberMap Y j (g.1 x) := by
    intro i
    cases h : f.1.1 i with
    | none => exact ⟨Sum.inl PUnit.unit, rfl, fun j g hc => by cases hc⟩
    | some j =>
      obtain ⟨g, hgx⟩ := MfldOp.Fam.exists_emb_of_index_eq_some f h
      refine ⟨Sum.inr ⟨j, ⟨g.1, g.2⟩⟩, rfl, fun j' g' hc => ?_⟩
      obtain ⟨rfl, hgg⟩ := Sigma.mk.inj (Sum.inr.inj hc)
      rw [← eq_of_heq hgg]
      exact hgx
  choose c hc₁ hc₂ using key
  refine ⟨⟨c, fun i j g _ => MfldCat.injective_forget_map g, fun i i' j g g' hii' hg hg' => ?_⟩,
    funext hc₁, hc₂⟩
  exact disjoint_range_member f hii' (hc₂ i j g hg) (hc₂ i' j g' hg')

/-- The members of a morphism of families are unique. -/
theorem IsMembers.unique {X Y : MfldOp.Fam.{u} n} {f : X ⟶ Y} {F F' : famObj X ⟶ famObj Y}
    (h : IsMembers f F) (h' : IsMembers f F') : F = F' := by
  refine Subtype.ext (funext fun i => ?_)
  cases hi : f.1.1 i with
  | none =>
    rw [eq_inl_of_index_eq_none ((congrFun h.1 i).trans hi),
      eq_inl_of_index_eq_none ((congrFun h'.1 i).trans hi)]
  | some j =>
    obtain ⟨g, hg⟩ := exists_eq_inr ((congrFun h.1 i).trans hi)
    obtain ⟨g', hg'⟩ := exists_eq_inr ((congrFun h'.1 i).trans hi)
    obtain rfl : g = g' := MfldCat.Hom.ext fun x =>
      (isOpenEmbedding_memberMap Y j).injective
        ((h.2 i j g hg x).symm.trans (h'.2 i j g' hg' x))
    rw [hg, hg']

/-- The members of a morphism of families, as a morphism of families of objects. -/
def members {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) : famObj X ⟶ famObj Y :=
  (exists_isMembers f).choose

/-- The chosen members are members. -/
theorem isMembers_members {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) : IsMembers f (members f) :=
  (exists_isMembers f).choose_spec

/-- The functor from finite families of manifolds to families of objects of `MfldCat n` that
sends a morphism to its members. -/
def toFam (n : ℕ) : MfldOp.Fam.{u} n ⥤ FamCat.{u} n where
  obj := famObj
  map := members
  map_id X := (isMembers_members (𝟙 X)).unique ⟨rfl, fun i j g hg x => by
    obtain ⟨rfl, hgg⟩ := Sigma.mk.inj (Sum.inr.inj hg)
    rw [← eq_of_heq hgg]
    rfl⟩
  map_comp {X Y Z} f g := (isMembers_members (f ≫ g)).unique ⟨funext fun i => by
    rw [InfinityCat.OperadicNerve.Fam.Hom.index_comp, (isMembers_members f).1,
      (isMembers_members g).1]
    rfl, fun i m k hk x => by
    obtain ⟨j, a, b, ha, hb, rfl⟩ :=
      (InfinityCat.OperadicNerve.Fam.compComponent_eq_inr_iff _ _ _ _).1 hk
    change g.1.2 (f.1.2 (memberMap X i x)) = _
    rw [(isMembers_members f).2 i j a ha x, (isMembers_members g).2 j m b hb]
    rfl⟩

/-- Taking members is bijective. -/
theorem bijective_members (X Y : MfldOp.Fam.{u} n) :
    Function.Bijective (members (X := X) (Y := Y)) := by
  refine ⟨fun f f' h => ?_, fun F => ?_⟩
  · have h₁ := (isMembers_members f).1
    rw [h, (isMembers_members f').1] at h₁
    refine hom_ext h₁.symm fun i x => ?_
    cases hi : f'.1.1 i with
    | none =>
      exact (MfldOp.Fam.hom_apply_of_index_eq_none f ((congrFun h₁ i).symm.trans hi) x).trans
        (MfldOp.Fam.hom_apply_of_index_eq_none f' hi x).symm
    | some j =>
      obtain ⟨g, hg⟩ := exists_eq_inr ((congrFun (isMembers_members f').1 i).trans hi)
      rw [(isMembers_members f').2 i j g hg, (isMembers_members f).2 i j g (h ▸ hg)]
  · choose g hg using fun (i : Fin X.1) (j : Fin Y.1)
      (h : InfinityCat.OperadicNerve.Fam.Hom.index F i = some j) => exists_eq_inr h
    obtain ⟨f, hf₁, hf₂⟩ := exists_hom_of_members (X := X) (Y := Y)
      (InfinityCat.OperadicNerve.Fam.Hom.index (X := famObj X) (Y := famObj Y) F)
      (fun i j h => (g i j h).1)
      (fun i j h => F.2.1 i j _ (hg i j h))
      (fun i i' j h h' hii' => F.2.2 i i' j _ _ hii' (hg i j h) (hg i' j h'))
    refine ⟨f, (isMembers_members f).unique ⟨hf₁.symm, fun i j k hk x => ?_⟩⟩
    obtain ⟨-, hgk⟩ := Sigma.mk.inj (Sum.inr.inj ((hg i j (index_eq_some hk)).symm.trans hk))
    rw [hf₂ i j (index_eq_some hk) x, eq_of_heq hgk]

/-- The members of a morphism of families depend continuously on it. -/
theorem continuous_members (X Y : MfldOp.Fam.{u} n) :
    Continuous (members (X := X) (Y := Y)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_iff_continuousAt.2 fun f₀ => ?_) _
  let U : Set (X ⟶ Y) := {f | f.1.1 i = f₀.1.1 i}
  have hU : IsOpen U :=
    ((MfldOp.Fam.isLocallyConstant_hom_index X Y).comp fun α => α i).isOpen_fiber _
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds (show f₀ ∈ U from rfl))
  rw [continuousOn_iff_continuous_domRestrict]
  cases h₀ : f₀.1.1 i with
  | none =>
    exact continuous_const.congr fun f => (eq_inl_of_index_eq_none (F := members f.1)
      (((congrFun (isMembers_members f.1).1 i).trans f.2).trans h₀)).symm
  | some j =>
    choose g hg using fun f : U => exists_eq_inr (F := members f.1)
      (((congrFun (isMembers_members f.1).1 i).trans f.2).trans h₀)
    have hgc : Continuous g := MfldCat.continuous_iff.2 <|
      continuous_member continuous_subtype_val fun f => (isMembers_members f.1).2 i j _ (hg f)
    have hc : Continuous fun f : U =>
        (Sum.inr ⟨j, g f⟩ : InfinityCat.OperadicNerve.Fam.Component (famObj X) (famObj Y) i) :=
      continuous_inr.comp (continuous_sigmaMk.comp hgc)
    exact hc.congr fun f => (hg f).symm

/-- The homeomorphism from the space of morphisms of two families of manifolds to the space of
their members. -/
def homHomeomorph (X Y : MfldOp.Fam.{u} n) : (X ⟶ Y) ≃ₜ (famObj X ⟶ famObj Y) where
  toEquiv := Equiv.ofBijective _ (bijective_members X Y)
  continuous_toFun := continuous_members X Y
  continuous_invFun := by
    let e := Equiv.ofBijective _ (bijective_members X Y)
    have he : ∀ F, IsMembers (e.symm F) F := fun F => by
      simpa [e, Equiv.ofBijective_apply_symm_apply] using isMembers_members (e.symm F)
    refine MfldOp.Fam.continuous_hom_of_uncurry ?_ ?_
    · -- the values on the members
      let ψ : ∀ i, InfinityCat.OperadicNerve.Fam.Component (famObj X) (famObj Y) i × X.2 i →
          Y.pointed := fun i p => Sum.elim (fun _ => Sum.inr PUnit.unit)
            (fun q => memberMap Y q.1 (q.2.1 p.2)) p.1
      have hψ : ∀ i, Continuous (ψ i) := fun i => by
        have : LocallyCompactSpace (X.2 i) := (X.2 i).2.locallyCompactSpace
        have h : Continuous fun p : X.2 i ×
            InfinityCat.OperadicNerve.Fam.Component (famObj X) (famObj Y) i => ψ i (p.2, p.1) := by
          refine ProdSumDom.continuous_prod_sum continuous_const
            (ProdSumDom.continuous_prod_sigma fun j => ?_)
          exact (isOpenEmbedding_memberMap Y j).continuous.comp
            (continuous_eval.comp (((MfldCat.continuous_val _ _).comp continuous_snd).prodMk
              continuous_fst))
        exact h.comp continuous_swap
      refine ProdSumDom.continuous_prod_sum (ProdSumDom.continuous_prod_sigma fun i => ?_) ?_
      · refine ((hψ i).comp (((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).congr
            fun p => ?_
        obtain ⟨F, x⟩ := p
        change ψ i (F.1 i, x) = (e.symm F).1.2 (memberMap X i x)
        cases hi : (e.symm F).1.1 i with
        | none =>
          rw [eq_inl_of_index_eq_none ((congrFun (he F).1 i).trans hi)]
          exact (MfldOp.Fam.hom_apply_of_index_eq_none _ hi x).symm
        | some j =>
          obtain ⟨g, hg⟩ := exists_eq_inr ((congrFun (he F).1 i).trans hi)
          rw [(he F).2 i j g hg x, hg]
          rfl
      · refine (continuous_const (y := (Sum.inr PUnit.unit : Y.pointed))).congr fun p => ?_
        exact (MfldOp.Fam.hom_apply_inr (e.symm p.1) p.2).symm
    · have hl : IsLocallyConstant fun F : famObj X ⟶ famObj Y =>
          InfinityCat.OperadicNerve.Fam.Hom.index F :=
        InfinityCat.OperadicNerve.Fam.isLocallyConstant_hom_index _ _
      convert hl using 1
      exact funext fun F => (he F).1.symm

/-- The simplicial functor from families of manifolds to families of objects of `MfldCat n`. -/
def toFamEnriched (n : ℕ) : EnrichedFunctor SSet.{u} (MfldOp.Fam.{u} n) (FamCat.{u} n) where
  obj := famObj
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_members X Y⟩)
  map_id X := by
    change (Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat X)) ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_members X X⟩) =
        Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat (famObj X))
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    ext
    exact (toFam n).map_id X
  map_comp X Y Z := by
    change (Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat X Y Z)) ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_members X Z⟩) =
      (TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_members X Y⟩) ⊗ₘ
          TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_members Y Z⟩)) ≫
        Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫
          TopCat.toSSet.map (eComp TopCat (famObj X) (famObj Y) (famObj Z))
    rw [Category.assoc, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc,
      ← Functor.map_comp]
    congr 2
    ext p
    exact (toFam n).map_comp p.1 p.2

/-- The simplicial functor of members is an isomorphism on the mapping objects. -/
instance isIso_toFamEnriched_map (X Y : MfldOp.Fam.{u} n) :
    IsIso ((toFamEnriched n).map X Y) := by
  have : IsIso (TopCat.ofHom ⟨_, continuous_members X Y⟩) :=
    (TopCat.isoOfHomeo (X := TopCat.of (X ⟶ Y)) (Y := TopCat.of (famObj X ⟶ famObj Y))
      (homHomeomorph X Y)).isIso_hom
  exact inferInstanceAs (IsIso (TopCat.toSSet.map _))

/-- The functor underlying the simplicial functor of members is that of members. -/
theorem underlying_toFamEnriched (n : ℕ) :
    CoherentNerve.underlying (toFamEnriched.{u} n) = toFam.{u} n := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  rw [CoherentNerve.underlying_map, MfldOp.Fam.homEquiv'_eq]
  exact InfinityCat.OperadicNerve.Fam.homEquiv'_symm_eq _

/-- The map from `MfldOp n` to the operadic nerve of `MfldCat n` that takes members is an
isomorphism. -/
theorem isIso_mapOfEnriched_toFamEnriched (n : ℕ) :
    IsIso (CoherentNerve.mapOfEnriched (toFamEnriched.{u} n)) :=
  isIso_mapOfEnriched _ Function.bijective_id

/-- The ∞-category of finite families of finitary `n`-manifolds is isomorphic to the operadic
nerve of the topological category of finitary `n`-manifolds. -/
def operadicIso (n : ℕ) :
    MfldOp.{u} n ≅ InfinityCat.OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp :=
  @asIso _ _ _ _ (CoherentNerve.mapOfEnriched (toFamEnriched n))
    (isIso_mapOfEnriched_toFamEnriched n)

/-- The isomorphism with the operadic nerve is over the nerve of pointed finite sets. -/
@[simp]
theorem operadicIso_hom_comp_proj (n : ℕ) :
    (operadicIso.{u} n).hom ≫
        InfinityCat.OperadicNerve.proj (MfldCat.forget n) MfldCat.continuous_comp =
      MfldOp.proj n := by
  ext d S
  refine toNerveApp_comp_enriched (toFamEnriched n) (MfldOp.Fam.isConstantOnEdges_indexFunctor n)
    (InfinityCat.OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) ?_ d.unop.len S
  rw [underlying_toFamEnriched]
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  exact (isMembers_members f).1

/-- The inverse isomorphism is over the nerve of pointed finite sets. -/
@[simp]
theorem operadicIso_inv_comp_proj (n : ℕ) :
    (operadicIso.{u} n).inv ≫ MfldOp.proj n =
      InfinityCat.OperadicNerve.proj (MfldCat.forget n) MfldCat.continuous_comp := by
  rw [Iso.inv_comp_eq, operadicIso_hom_comp_proj]

/-- The isomorphism keeps the family of a vertex. -/
theorem family_operadicIso_hom_app (v : (MfldOp.{u} n) _⦋0⦌) :
    InfinityCat.OperadicNerve.family ((operadicIso n).hom.app _ v) = famObj (MfldOp.family v) :=
  rfl

/-- The inverse isomorphism keeps the family of a vertex. -/
theorem family_operadicIso_inv_app
    (v : (InfinityCat.OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp) _⦋0⦌) :
    famObj (MfldOp.family ((operadicIso n).inv.app _ v)) = InfinityCat.OperadicNerve.family v := by
  rw [← family_operadicIso_hom_app]
  exact congrArg InfinityCat.OperadicNerve.family
    (congrArg (fun φ => φ.app (op ⦋0⦌) v) (operadicIso n).inv_hom_id)

/-- The isomorphism sends a chain of morphisms of families to the chain of their members. -/
theorem ofNerve_comp_operadicIso_hom (n : ℕ) :
    CoherentNerve.ofNerve (MfldOp.Fam.{u} n) ≫ (operadicIso n).hom =
      CategoryTheory.nerveMap (toFam n) ≫ CoherentNerve.ofNerve (FamCat.{u} n) := by
  rw [← underlying_toFamEnriched]
  exact ofNerve_comp_mapOfEnriched (toFamEnriched n)

end HomologyTheories
