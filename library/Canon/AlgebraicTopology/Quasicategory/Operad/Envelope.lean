import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.FreeGroup.Basic


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory.FinPointed

def RestrictsInert {a b : FinPointed} (α : a ⟶ b) (S : Set (Option (Fin a)))
    (S' : Set (Option (Fin b))) : Prop :=
  (∀ i ∈ S, α.hom.toFun i ∈ S') ∧ ∀ j : Fin b, some j ∈ S' → ∃! i, i ∈ S ∧ α.hom.toFun i = some j

structure BinaryCover : Type where
  n : ℕ
  S : Set (Option (Fin n))
  T : Set (Option (Fin n))
  base_mem_S : none ∈ S
  base_mem_T : none ∈ T
  union_eq : S ∪ T = Set.univ

instance : Category BinaryCover where
  Hom x y := {α : FinPointed.of x.n ⟶ FinPointed.of y.n //
    RestrictsInert α x.S y.S ∧ RestrictsInert α x.T y.T}
  id x := ⟨𝟙 _, by
    have h : ∀ S : Set (Option (Fin x.n)), RestrictsInert (𝟙 (FinPointed.of x.n)) S S :=
      fun S => ⟨fun i hi => hi, fun j hj => ⟨some j, ⟨hj, rfl⟩, fun i hi => hi.2⟩⟩
    exact ⟨h _, h _⟩⟩
  comp {x y z} f g := ⟨f.1 ≫ g.1, by
    have h : ∀ {S : Set (Option (Fin x.n))} {S' : Set (Option (Fin y.n))}
        {S'' : Set (Option (Fin z.n))}, RestrictsInert f.1 S S' → RestrictsInert g.1 S' S'' →
        RestrictsInert (f.1 ≫ g.1) S S'' := by
      rintro S S' S'' ⟨h₁, u₁⟩ ⟨h₂, u₂⟩
      refine ⟨fun i hi => h₂ _ (h₁ i hi), fun j hj => ?_⟩
      obtain ⟨_ | k, ⟨hk, hkj⟩, hk'⟩ := u₂ j hj
      · exact (Option.some_ne_none j (hkj.symm.trans g.1.hom.map_point)).elim
      obtain ⟨i, ⟨hi, hik⟩, hi'⟩ := u₁ k hk
      refine ⟨i, ⟨hi, ?_⟩, fun i' hi'' => hi' i' ⟨hi''.1, hk' _ ⟨h₁ _ hi''.1, hi''.2⟩⟩⟩
      change g.1.hom.toFun (f.1.hom.toFun i) = some j
      rw [hik, hkj]
    exact ⟨h f.2.1 g.2.1, h f.2.2 g.2.2⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def BinaryCover.colour : Fin 3 → BinaryCover :=
  ![⟨1, Set.univ, {none}, trivial, rfl, Set.univ_union _⟩,
    ⟨1, Set.univ, Set.univ, trivial, trivial, Set.union_self _⟩,
    ⟨1, {none}, Set.univ, rfl, trivial, Set.union_univ _⟩]

end CategoryTheory.FinPointed

abbrev FinFreeGrp := InducedCategory GrpCat.{0} fun n : ℕ => GrpCat.of (FreeGroup (Fin n))

namespace SSet

variable {C O : SSet.{u}}

abbrev binaryCoverOperad : SSet.{u} := uliftFunctor.obj (nerve FinPointed.BinaryCover)

def binaryCoverOperad.proj : binaryCoverOperad.{u} ⟶ finPointedNerve.{u} :=
  uliftFunctor.map (nerveMap { obj := fun x => FinPointed.of x.n, map := fun f => f.1 })

def hornLeg (i : Fin 2) : (Λ[2, 2] : SSet.{u}) _⦋1⦌ :=
  horn.edge 2 2 i.castSucc 2 (Fin.le_last _) (by fin_cases i <;> decide)

def hornConePoint : (Λ[2, 2] : SSet.{u}) _⦋0⦌ := (Λ[2, 2] : SSet.{u}).δ 0 (hornLeg 0)

structure CospanPresentation where
  toFun : binaryCoverOperad.{u} ⟶ (ihom (Λ[2, 2] : SSet.{u})).obj finPointedNerve.{u}
  eval_cone : toFun ≫ evalAt _ hornConePoint = binaryCoverOperad.proj
  leg (x : FinPointed.BinaryCover) (i : Fin 2) :
    ∃ (m : ℕ) (ι : FinPointed.of m ⟶ FinPointed.of x.n),
    (homOfVertex (toFun.app _ (ULift.up (ComposableArrows.mk₀ x)))).app _ (hornLeg i) =
      finStarEdge ι ∧ Function.Injective ι.hom.toFun ∧
        Set.range ι.hom.toFun = if i = 0 then x.S else x.T

def correspondenceOperad (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u}) : SSet.{u} :=
  pullback ((ihom (Λ[2, 2] : SSet.{u})).map p) κ.toFun

def correspondenceOperad.conePoint (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u}) :
    correspondenceOperad κ p ⟶ O :=
  pullback.fst _ _ ≫ evalAt O hornConePoint

abbrev binaryCoverPullback (p : O ⟶ finPointedNerve.{u}) : SSet.{u} :=
  pullback p binaryCoverOperad.proj

def correspondenceOperad.forget (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u}) :
    correspondenceOperad κ p ⟶ binaryCoverPullback p :=
  pullback.lift (correspondenceOperad.conePoint κ p) (pullback.snd _ _) (by
    have h : (ihom (Λ[2, 2] : SSet.{u})).map p ≫ evalAt finPointedNerve.{u} hornConePoint =
        evalAt O hornConePoint ≫ p := by
      rw [evalAt, evalAt, Category.assoc, ← ihom.ev_naturality]
      simp only [comp_lift_assoc, lift_whiskerLeft_assoc, comp_const, Category.comp_id,
        Category.id_comp]
    change pullback.fst _ _ ≫ evalAt O hornConePoint ≫ p = _
    rw [← κ.eval_cone, ← h, pullback.condition_assoc]
    rfl)

abbrev operadicEnvelope (f : C ⟶ O) (p : O ⟶ finPointedNerve.{u}) : SSet.{u} :=
  pullback f ((activeArrowCategory p).ι ≫ evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 0))

def operadicEnvelope.arrow (f : C ⟶ O) (p : O ⟶ finPointedNerve.{u}) :
    operadicEnvelope f p ⟶ (ihom Δ[1]).obj O :=
  pullback.snd _ _ ≫ Subcomplex.ι _

def operadicEnvelope.proj (f : C ⟶ O) (p : O ⟶ finPointedNerve.{u}) : operadicEnvelope f p ⟶ O :=
  operadicEnvelope.arrow f p ≫ evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 1)

abbrev trivialEnvelope (p : O ⟶ finPointedNerve.{u}) : SSet.{u} :=
  operadicEnvelope (trivialSuboperad p).ι p

abbrev selfEnvelope (p : O ⟶ finPointedNerve.{u}) : SSet.{u} := operadicEnvelope (𝟙 O) p

def operadicEnvelope.map {C' : SSet.{u}} {f : C ⟶ O} {f' : C' ⟶ O} (g : C ⟶ C') (h : g ≫ f' = f)
    (p : O ⟶ finPointedNerve.{u}) : operadicEnvelope f p ⟶ operadicEnvelope f' p :=
  pullback.map _ _ _ _ g (𝟙 _) (𝟙 _) (by simp only [h, Category.comp_id])
    (by simp only [Category.comp_id, Category.id_comp])

def selfEnvelope.diagonal (p : O ⟶ finPointedNerve.{u}) : O ⟶ selfEnvelope p :=
  pullback.lift (𝟙 O) (Subcomplex.lift (curry (snd Δ[1] O)) (by
    refine le_sSup (s := Set.ofPred fun A : ((ihom Δ[1]).obj O).Subcomplex =>
      ∀ s ∈ A.obj (op ⦋0⦌), IsActiveOver p (edgeOfArrowVertex s)) ?_
    rintro _ ⟨x, rfl⟩
    have h : edgeOfArrowVertex ((curry (snd Δ[1] O)).app _ x) =
        O.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := by
      rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, ← curry_natural_left, uncurry_curry,
        whiskerLeft_snd, lift_snd_assoc, yonedaEquiv_comp]
      rfl
    rw [h, IsActiveOver, NatTrans.naturality_apply]
    generalize p.app _ x = v
    obtain ⟨v⟩ := v
    intro i hi
    change ((v : Fin 1 ⥤ FinPointed).map (𝟙 0)).hom.toFun i = none at hi
    exact (congrArg (fun f => f.hom.toFun i) ((v : Fin 1 ⥤ FinPointed).map_id 0)).symm.trans hi))
    (by
      change 𝟙 O ≫ 𝟙 O = curry (snd Δ[1] O) ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0)
      rw [Category.comp_id, evalAt, ← Category.assoc, comp_lift, comp_const,
        Category.comp_id]
      have h : lift (const (stdSimplex.obj₀Equiv.symm 0)) (curry (snd Δ[1] O)) =
          lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 O) ≫ Δ[1] ◁ curry (snd Δ[1] O) := by
        simp only [lift_whiskerLeft, Category.id_comp]
      rw [h, Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd])

def correspondenceOperad.diagonal (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u}) :
    correspondenceOperad κ p ⟶ selfEnvelope p :=
  correspondenceOperad.conePoint κ p ≫ selfEnvelope.diagonal p

/-- The map that restricts a cospan `X_S ⟶ X ⟵ X_T` of operations of an ∞-operad `O^⊗` to its leg
`i`: it sends the cospan to `X_S ⟶ X` for `i = 0` and to `X_T ⟶ X` for `i = 1`, as an object of the
envelope of the trivial operad of `O^⊗`.

In the source the underlying ∞-category of `O^⊗` is a contractible Kan complex.  Whenever it is a
Kan complex there is exactly one such map
(`ComplementaryLemmas.InertArrows.nonempty_unique_legRestriction`).  If an operation with one input is not
invertible there is none: the leg `X_S` varies by such operations, and the trivial operad has only
the inert ones.

See more: standard textbooks
See more: lurie-ha p.914
Convention: the hypothesis on `O^⊗` is not a part of the structure; an ∞-operad whose underlying ∞-category is not a Kan complex has no leg restriction. -/
structure LegRestriction (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u})
    (i : Fin 2) where
  /-- The map to the envelope. -/
  toHom : correspondenceOperad κ p ⟶ trivialEnvelope p
  /-- The arrow that it gives is the leg `i` of the cospan. -/
  restrict : toHom ≫ operadicEnvelope.arrow _ p =
    pullback.fst _ _ ≫ (pre (yonedaEquiv.symm (hornLeg i))).app O

def stdSimplex.maxOne : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app k := TypeCat.ofHom fun x : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj k =>
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun j => max ((stdSimplex.objEquiv x.1).toOrderHom j)
          ((stdSimplex.objEquiv x.2).toOrderHom j),
        fun _ _ h => max_le_max ((stdSimplex.objEquiv x.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    ext
    rfl

structure LegTransformation {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} (ι : LegRestriction κ p i) where
  htpy : correspondenceOperad κ p ⊗ Δ[1] ⟶ selfEnvelope p
  arrow_eq : htpy ≫ operadicEnvelope.arrow _ p =
    curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ stdSimplex.maxOne) (snd _ _ ≫ fst _ _) ≫
      uncurry (pullback.fst _ _ ≫ (pre (yonedaEquiv.symm (hornLeg i))).app O))

def LegTransformation.inducedMap {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} {ι : LegRestriction κ p i} (T : LegTransformation ι) (q : C ⟶ O)
    (G : (edgePreservingFunctors (operadicEnvelope.proj (𝟙 O) p) q
      (IsCocartesianEdge (operadicEnvelope.proj _ p)) (IsCocartesianEdge q) : SSet.{u}) _⦋0⦌) :
    correspondenceOperad κ p ⊗ Δ[1] ⟶ C :=
  T.htpy ≫ relativeFunctorSpace.toHom G.1

def activeSlice (p : O ⟶ finPointedNerve.{u}) (Z : (activeSubcategory p : SSet.{u}) _⦋0⦌) :
    SSet.{u} :=
  pullback (evalAt (K := Δ[1]) (activeSubcategory p : SSet.{u}) (stdSimplex.obj₀Equiv.symm 1))
    (const (X := Δ[0]) Z)

def activeSlice.source (p : O ⟶ finPointedNerve.{u}) (Z : (activeSubcategory p : SSet.{u}) _⦋0⦌) :
    activeSlice p Z ⟶ O :=
  pullback.fst _ _ ≫ evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 0) ≫ (activeSubcategory p).ι

def sliceCorrespondence (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u})
    (Z : (activeSubcategory p : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (pullback.fst _ _ ≫ evalAt O hornConePoint : correspondenceOperad κ p ⟶ O)
    (activeSlice.source p Z)

def sliceTrivial (p : O ⟶ finPointedNerve.{u}) (Z : (activeSubcategory p : SSet.{u}) _⦋0⦌) :
    SSet.{u} :=
  pullback (trivialSuboperad p).ι (activeSlice.source p Z)

structure SliceLegRestriction {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} (ι : LegRestriction κ p i) (Z : (activeSubcategory p : SSet.{u}) _⦋0⦌) where
  toHom : sliceCorrespondence κ p Z ⟶ sliceTrivial p Z
  fst_eq : toHom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ι.toHom ≫ pullback.fst _ _
  witness : sliceCorrespondence κ p Z ⟶ (ihom Δ[2]).obj O
  witness_leg : witness ≫ (pre (stdSimplex.δ 2)).app O =
    pullback.fst _ _ ≫ pullback.fst _ _ ≫ (pre (yonedaEquiv.symm (hornLeg i))).app O
  witness_slice : witness ≫ (pre (stdSimplex.δ 0)).app O =
    pullback.snd _ _ ≫ pullback.fst _ _ ≫ (ihom Δ[1]).map (activeSubcategory p).ι
  witness_comp : witness ≫ (pre (stdSimplex.δ 1)).app O =
    toHom ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ (ihom Δ[1]).map (activeSubcategory p).ι

def relativeFunctorSpace.precomp {A A' S : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) : relativeFunctorSpace f q ⟶ relativeFunctorSpace f' q :=
  pullback.map _ _ _ _ ((pre g).app C) (𝟙 _) ((pre g).app S) ((pre g).naturality q).symm (by
    rw [Category.id_comp, const_comp, ← yonedaEquiv_comp, curry_pre_app,
      whiskerRight_fst_assoc, h])

def envelopeFunctors (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) :
    (relativeFunctorSpace (operadicEnvelope.proj (trivialSuboperad p).ι p) q).Subcomplex :=
  edgePreservingFunctors _ q (IsCocartesianEdge (operadicEnvelope.proj _ p)) (IsCocartesianEdge q)

def correspondenceAlgebras (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u})
    (q : C ⟶ O) :
    (relativeFunctorSpace (correspondenceOperad.conePoint κ p) q).Subcomplex :=
  edgePreservingFunctors _ q (IsInertOver (correspondenceOperad.conePoint κ p ≫ p))
    (IsInertOver (q ≫ p))

def LegRestriction.overHom {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} (ι : LegRestriction κ p i) (q : C ⟶ O) :
    relativeFunctorSpace (operadicEnvelope.proj (trivialSuboperad p).ι p) q ⟶
      relativeFunctorSpace (correspondenceOperad.conePoint κ p) q :=
  relativeFunctorSpace.precomp ι.toHom (by
    have h : (yonedaEquiv.symm (hornLeg i)).app _ (stdSimplex.obj₀Equiv.symm 1) =
        hornConePoint := by
      fin_cases i <;> apply Subtype.ext <;> apply stdSimplex.ext <;> intro j <;>
        fin_cases j <;> rfl
    have hpre : (pre (yonedaEquiv.symm (hornLeg i))).app O ≫
        evalAt O (stdSimplex.obj₀Equiv.symm 1) = evalAt O hornConePoint := by
      rw [← h, evalAt, evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      have : lift (const (stdSimplex.obj₀Equiv.symm 1))
          ((pre (yonedaEquiv.symm (hornLeg i))).app O) =
          lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
            Δ[1] ◁ (pre (yonedaEquiv.symm (hornLeg i))).app O := by
        simp only [lift_whiskerLeft, Category.id_comp]
      rw [this, Category.assoc, id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc,
        const_comp]
    change (ι.toHom ≫ operadicEnvelope.arrow _ p) ≫ evalAt O _ =
      pullback.fst _ _ ≫ evalAt O hornConePoint
    rw [ι.restrict]
    exact (Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) hpre)) q

def LegRestriction.restrictAlgebras {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} (ι : LegRestriction κ p i) (q : C ⟶ O)
    (hι : ∀ v ∈ (envelopeFunctors p q).obj (op ⦋0⦌), ∀ e,
      IsInertOver (correspondenceOperad.conePoint κ p ≫ p) e →
        IsInertOver (q ≫ p) ((relativeFunctorSpace.toHom v).app _ (ι.toHom.app _ e))) :
    (envelopeFunctors p q : SSet.{u}) ⟶ (correspondenceAlgebras κ p q : SSet.{u}) :=
  Subcomplex.lift ((envelopeFunctors p q).ι ≫ ι.overHom q) (by
    refine le_sSup (s := Set.ofPred fun A : (relativeFunctorSpace _ q).Subcomplex =>
      ∀ s ∈ A.obj (op ⦋0⦌), ∀ e, IsInertOver (correspondenceOperad.conePoint κ p ≫ p) e →
        IsInertOver (q ≫ p) ((relativeFunctorSpace.toHom s).app _ e)) ?_
    rintro _ ⟨v, rfl⟩ e he
    have h1 : ι.overHom q ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (pre ι.toHom).app C :=
      pullback.lift_fst _ _ _
    have h2 : relativeFunctorSpace.toHom ((ι.overHom q).app _ v.1) =
        ι.toHom ≫ relativeFunctorSpace.toHom v.1 := by
      rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, ← NatTrans.comp_app_apply, h1,
        NatTrans.comp_app_apply, homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp,
        uncurry_pre_app, lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id,
        Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (ι.toHom ≫ _)
          (stdSimplex.isTerminalObj₀.from _)]
    change IsInertOver (q ≫ p) ((relativeFunctorSpace.toHom ((ι.overHom q).app _ v.1)).app _ e)
    rw [h2]
    exact hι v.1 v.2 e he)

def reducedEnvelope (q : C ⟶ O) (pE : O ⟶ finPointedNerve.{u}) :
    (operadicEnvelope q pE).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v =>
    IsEquivalenceEdge (edgeOfArrowVertex ((operadicEnvelope.arrow q pE).app _ v))

structure CocartesianTransport (p : C ⟶ finPointedNerve.{u}) {m n : ℕ}
    (f : FinPointed.of m ⟶ FinPointed.of n) where
  htpy : fiber p (finStarVertex m) ⊗ Δ[1] ⟶ C
  over : htpy ≫ p = snd _ _ ≫ yonedaEquiv.symm (finStarEdge f)
  zero : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ htpy = pullback.fst _ _
  cocartesian (x : (fiber p (finStarVertex m)) _⦋0⦌) :
    IsCocartesianEdge p (natTransComponent htpy x)

def CocartesianTransport.pushforward {p : C ⟶ finPointedNerve.{u}} {m n : ℕ}
    {f : FinPointed.of m ⟶ FinPointed.of n} (T : CocartesianTransport p f) :
    fiber p (finStarVertex m) ⟶ fiber p (finStarVertex n) :=
  pullback.lift (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ T.htpy)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, T.over, lift_snd_assoc, const_comp, comp_const]
      exact congrArg const (congrArg ULift.up (ComposableArrows.ext₀ rfl)))

structure TensorDiagram (p : C ⟶ finPointedNerve.{u}) (n : ℕ) where
  restrict (i : Fin n) : CocartesianTransport p (FinPointed.proj n i)
  multiply : CocartesianTransport p (FinPointed.fold n)

def TensorDiagram.toPow {p : C ⟶ finPointedNerve.{u}} {n : ℕ} (T : TensorDiagram p n) :
    fiber p (finStarVertex n) ⟶ ∏ᶜ fun _ : Fin n => fiber p (finStarVertex 1) :=
  Pi.lift fun i => (T.restrict i).pushforward

def TensorDiagram.mul {p : C ⟶ finPointedNerve.{u}} {n : ℕ} (T : TensorDiagram p n) :
    fiber p (finStarVertex n) ⟶ fiber p (finStarVertex 1) :=
  T.multiply.pushforward

structure TensorDiagram.PowInverse {p : C ⟶ finPointedNerve.{u}} {n : ℕ}
    (T : TensorDiagram p n) where
  inv : (∏ᶜ fun _ : Fin n => fiber p (finStarVertex 1)) ⟶ fiber p (finStarVertex n)
  unit : fiber p (finStarVertex n) ⊗ Δ[1] ⟶ fiber p (finStarVertex n)
  unit_zero : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ unit = 𝟙 _
  unit_one : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ unit = T.toPow ≫ inv
  unit_iso (x : (fiber p (finStarVertex n)) _⦋0⦌) : IsEquivalenceEdge (natTransComponent unit x)
  counit : (∏ᶜ fun _ : Fin n => fiber p (finStarVertex 1)) ⊗ Δ[1] ⟶
    ∏ᶜ fun _ : Fin n => fiber p (finStarVertex 1)
  counit_zero : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ counit = 𝟙 _
  counit_one : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ counit = inv ≫ T.toPow
  counit_iso (x : (∏ᶜ fun _ : Fin n => fiber p (finStarVertex 1)) _⦋0⦌) :
    IsEquivalenceEdge (natTransComponent counit x)

def TensorDiagram.tensor {p : C ⟶ finPointedNerve.{u}} {n : ℕ} {T : TensorDiagram p n}
    (P : T.PowInverse) : (∏ᶜ fun _ : Fin n => fiber p (finStarVertex 1)) ⟶
      fiber p (finStarVertex 1) :=
  P.inv ≫ T.mul

end SSet
