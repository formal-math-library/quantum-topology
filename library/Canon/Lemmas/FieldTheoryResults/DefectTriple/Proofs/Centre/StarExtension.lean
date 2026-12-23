/-
Extension of star actions from a full part with a strongly initial vertex.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictionExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SquaresExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StarPart
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.AlgebraLines

/-!
# Star actions extend from a full part with an initial vertex

On the part of the stars, the lines at the families of algebra colours extend from a full part
with a strongly initial vertex as coCartesian sections, the line at the module colour is given,
and each star extends from its two leaves, as its rays form an inert partition.  The stars meet
only at their leaves, so the extensions glue (compare Lurie, *Higher algebra*, 4.2.2.9).

## Main results

* `FieldTheoryResults.DefectTriple.hasExtensions_starAction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

/-- The ends of the star of a mixed family are not mixed. -/
theorem not_isMixed_starTarget (x : SmallFamily.{u}) (j : Fin 2) : ¬IsMixed (starTarget x j) :=
  match j with
  | 0 => fun h => h.1 (isAlgebraFamily_dropModules _)
  | 1 => fun h => h.2 rfl

/-- The centre and the two ends of the star of a mixed family differ. -/
theorem injective_starValue (x : {x : SmallFamily.{u} // IsMixed x}) :
    Function.Injective fun o : Option (ULift.{u} (Fin 2)) =>
      o.elim x.1 fun j => starTarget x.1 j.down := by
  have hc : ∀ j, starTarget x.1 j ≠ x.1 := fun j h =>
    not_isMixed_starTarget x.1 j (by rw [h]; exact x.2)
  have h01 : starTarget x.1 0 ≠ starTarget x.1 1 := fun h =>
    (show IsAlgebraFamily (starTarget x.1 1).obj from h ▸ isAlgebraFamily_dropModules _)
      (0 : Fin 1) (Set.mem_univ _)
  rintro (_ | ⟨⟨i⟩⟩) (_ | ⟨⟨j⟩⟩) h
  · rfl
  · exact absurd h.symm (hc j)
  · exact absurd h (hc i)
  · match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact absurd h h01
    | 1, 0 => exact absurd h.symm h01
    | 1, 1 => rfl

/-- The families of a simplex of a star. -/
theorem toStarPart_obj (x : {x : SmallFamily.{u} // IsMixed x}) {d : SimplexCategoryᵒᵖ}
    (s : (Star.{u} 2).obj d) (k : Fin (d.unop.len + 1)) :
    (((toStarPart x).app d s).1 : ComposableArrows SmallFamily.{u} d.unop.len).obj k =
      (Star.vertexAt s k).elim x.1 fun j => starTarget x.1 j.down := by
  change (Limits.WidePushoutShape.wideSpan x.1 (fun j : ULift.{u} (Fin 2) =>
    starTarget x.1 j.down) fun j => starProjection x.1 x.2.exists_point.choose_spec j.down).obj
      (Star.vertexAt s k) = _
  rcases Star.vertexAt s k with _ | j <;> rfl

/-- The families of a constant simplex. -/
theorem const_starVertex_obj (x : SmallFamily.{u}) {W : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (a : W.obj d) (k : Fin (d.unop.len + 1)) :
    (((SSet.const (starVertex x) : W ⟶ (starPart.{u} : SSet.{u})).app d a).1 :
      ComposableArrows SmallFamily.{u} d.unop.len).obj k = x :=
  rfl

/-- A vertex of a star, as a constant simplex of the part. -/
theorem toStarPart_const (x : {x : SmallFamily.{u} // IsMixed x}) {v : (Star.{u} 2) _⦋0⦌}
    {y : SmallFamily.{u}} (hv : (mixedStar x).app _ v = nerveEquiv.symm y) {W : SSet.{u}}
    {d : SimplexCategoryᵒᵖ} (a : W.obj d) :
    (toStarPart x).app d ((SSet.const v : W ⟶ Star.{u} 2).app d a) =
      (SSet.const (starVertex y) : W ⟶ (starPart.{u} : SSet.{u})).app d a := by
  have h : (toStarPart x).app _ v = starVertex y := Subtype.ext hv
  rw [← h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.const_comp v (toStarPart x) : (SSet.const v : W ⟶ Star.{u} 2) ≫ toStarPart x = _) d) a

/-- A simplex of a star without the centre is at one of the leaves. -/
theorem mem_points_leaf {d : SimplexCategoryᵒᵖ} (s : (Star.{u} 2).obj d)
    (h : Star.vertexAt s 0 ≠ none) : s ∈ (Star.points Star.leaf).obj d := by
  obtain ⟨⟨j⟩, hj⟩ := Option.ne_none_iff_exists'.1 h
  simp only [Star.points, Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨j, ⟨⟨(SimplexCategory.const d.unop ⦋0⦌ 0)⟩, ?_⟩⟩
  refine Star.simplex_ext fun k => ?_
  have f : Star.vertexAt s 0 ⟶ Star.vertexAt s k :=
    (s : ComposableArrows _ _).map (homOfLE (Fin.zero_le k))
  rw [hj] at f
  exact (Star.eq_some_of_hom f).symm

variable {E L V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The families at a family, in the two variables. -/
abbrev starLine (x : SmallFamily.{u}) (K W : SSet.{u}) :
    K ⊗ W ⟶ ((starPart.{u} : SSet.{u}) ⊗ K) ⊗ W :=
  lift (lift (SSet.const (starVertex x)) (fst K W)) (snd K W)

variable {T₀ T : SSet.{u}} (t : L ⟶ E) (p : E ⟶ NFin.{u}) {z : L _⦋0⦌} {P : L _⦋0⦌ → Prop}

/-- A line at a family that is not mixed extends from a full part with a strongly initial
vertex. -/
theorem exists_starLine_extension [IsSymmetricMonoidal q] (hz : IsStronglyInitial z) (hPz : P z)
    (b : L ⟶ V)
    (hb : b ≫ q = lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 L) ≫ smallProj t p)
    (i : T₀ ⟶ T) [Mono i] (f₀ : ((starPart.{u} : SSet.{u}) ⊗ L) ⊗ T₀ ⟶ V)
    (f₁ : ((starPart.{u} : SSet.{u}) ⊗ (L.fullSubcomplex_o P : SSet.{u})) ⊗ T ⟶ V)
    (h₀q : f₀ ≫ q = fst _ T₀ ≫ starPart.ι ▷ L ≫ smallProj t p)
    (h₁q : f₁ ≫ q = fst _ T ≫ (starPart.{u} : SSet.{u}) ◁ (L.fullSubcomplex_o P).ι ≫
      starPart.ι ▷ L ≫ smallProj t p)
    (hc : ((starPart.{u} : SSet.{u}) ◁ (L.fullSubcomplex_o P).ι) ▷ T₀ ≫ f₀ = _ ◁ i ≫ f₁)
    (hm₀ : lift (SSet.const (starVertex smallModule)) (𝟙 L) ▷ T₀ ≫ f₀ = fst L T₀ ≫ b)
    (hm₁ : lift (SSet.const (starVertex smallModule)) (𝟙 _) ▷ T ≫ f₁ =
      fst (L.fullSubcomplex_o P : SSet.{u}) T ≫ (L.fullSubcomplex_o P).ι ≫ b)
    (hP₀ : ∀ c, IsStarAction q b (lift (𝟙 _) (SSet.const c) ≫ f₀))
    (hP₁ : ∀ c, IsStarAction q ((L.fullSubcomplex_o P).ι ≫ b)
      (lift (𝟙 _) (SSet.const c) ≫ f₁))
    (x : SmallFamily.{u}) (hx : ¬IsMixed x) :
    ∃ g : L ⊗ T ⟶ V,
      g ≫ q = fst L T ≫ lift (SSet.const (starVertex x)) (𝟙 L) ≫ starPart.ι ▷ L ≫
        smallProj t p ∧
      (L.fullSubcomplex_o P).ι ▷ T ≫ g = starLine x _ T ≫ f₁ ∧
      L ◁ i ≫ g = starLine x L T₀ ≫ f₀ ∧
      (IsAlgebraFamily x.obj → ∀ (e : L _⦋1⦌) (c : T _⦋0⦌),
        IsCoCartesianEdge q (g.app _ (e, T.σ 0 c))) ∧
      (x = smallModule → g = fst L T ≫ b) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  by_cases ha : IsAlgebraFamily x.obj
  · obtain ⟨g, hgq, hgU, hgi, hge⟩ := exists_coCartesian_line_extension hq hz hPz
      (lift (SSet.const (starVertex x)) (𝟙 L) ≫ starPart.ι ▷ L ≫ smallProj t p) i
      (starLine x L T₀ ≫ f₀) (starLine x _ T ≫ f₁)
      (by rw [Category.assoc, h₀q]; ext d y; rfl)
      (by rw [Category.assoc, h₁q]; ext d y; rfl)
      (by
        ext d ⟨a, c⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d)
          ((((SSet.const (starVertex x) : T₀ ⟶ _).app d c, a), c) :
            (((starPart.{u} : SSet.{u}) ⊗ (L.fullSubcomplex_o P : SSet.{u})) ⊗ T₀).obj d))
      (fun e c => by
        refine (congrArg (IsCoCartesianEdge q) ?_).mp ((hP₀ c).line x ha e)
        exact congrArg (f₀.app (op ⦋1⦌)) (Prod.ext (Prod.ext
          (InfinityCat.const_app_one (A := L ⊗ T₀) (starVertex x) (e, T₀.σ 0 c)).symm rfl)
          (InfinityCat.const_app_one (A := (starPart.{u} : SSet.{u}) ⊗ L) c
            ((starPart : SSet.{u}).σ 0 (starVertex x), e))))
      (fun e c => by
        refine (congrArg (IsCoCartesianEdge q) ?_).mp ((hP₁ c).line x ha e)
        exact congrArg (f₁.app (op ⦋1⦌)) (Prod.ext (Prod.ext
          (InfinityCat.const_app_one (A := (L.fullSubcomplex_o P : SSet.{u}) ⊗ T) (starVertex x)
            (e, T.σ 0 c)).symm rfl)
          (InfinityCat.const_app_one
            (A := (starPart.{u} : SSet.{u}) ⊗ (L.fullSubcomplex_o P : SSet.{u})) c
            ((starPart : SSet.{u}).σ 0 (starVertex x), e))))
    exact ⟨g, hgq, hgU, hgi, fun _ => hge,
      fun e => absurd ha (by subst e; exact fun h => h (0 : Fin 1) (Set.mem_univ _))⟩
  · obtain rfl : x = smallModule := by_contra fun h => hx ⟨ha, h⟩
    refine ⟨fst L T ≫ b, by rw [Category.assoc, hb]; ext d y; rfl, ?_, ?_,
      fun h => absurd h ha, fun _ => rfl⟩
    · ext d ⟨a, c⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ d)
        ((a, c) : ((L.fullSubcomplex_o P : SSet.{u}) ⊗ T).obj d)).symm
    · ext d ⟨a, c⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm₀ d)
        ((a, c) : (L ⊗ T₀).obj d)).symm

/-- An extension over a star from a part that contains its leaves. -/
theorem exists_star_extension [IsSymmetricMonoidal q] [Quasicategory L]
    (x : {x : SmallFamily.{u} // IsMixed x}) (R : (L ⊗ T).Subcomplex)
    (N : ((starPart.{u} : SSet.{u}) ⊗ (L ⊗ T)).Subcomplex) (fN : (N : SSet.{u}) ⟶ V)
    (hfN : fN ≫ q = N.ι ≫ (starPart.{u} : SSet.{u}) ◁ fst L T ≫ starPart.ι ▷ L ≫ smallProj t p)
    (hKN : ∀ d s, s ∈ ((Star.points Star.leaf).unionProd R).obj d →
      (toStarPart x ▷ (L ⊗ T)).app d s ∈ N.obj d)
    (hray : ∀ (j : Fin 2) (y : (L ⊗ T) _⦋0⦌), (L ⊗ T).σ 0 y ∈ R.obj (op ⦋1⦌) → ∀ h,
      IsCoCartesianEdge q (fN.app _
        ⟨((toStarPart x).app _ (Star.rayEdge j).edge, (L ⊗ T).σ 0 y), h⟩)) :
    ∃ g : Star.{u} 2 ⊗ (L ⊗ T) ⟶ V,
      g ≫ q = toStarPart x ▷ (L ⊗ T) ≫
        (starPart.{u} : SSet.{u}) ◁ fst L T ≫ starPart.ι ▷ L ≫ smallProj t p ∧
      (∀ d s (hs : s ∈ ((Star.points Star.leaf).unionProd R).obj d),
        g.app d s = fN.app d ⟨_, hKN d s hs⟩) ∧
      ∀ (j : Fin 2) (y : (L ⊗ T) _⦋0⦌),
        IsCoCartesianEdge q (g.app _ ((Star.rayEdge j).edge, (L ⊗ T).σ 0 y)) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  let K : (Star.{u} 2 ⊗ (L ⊗ T)).Subcomplex := (Star.points Star.leaf).unionProd R
  let f : (K : SSet.{u}) ⟶ V :=
    Subcomplex.lift (K.ι ≫ toStarPart x ▷ (L ⊗ T))
      (by rintro d _ ⟨s, rfl⟩; exact hKN d s.1 s.2) ≫ fN
  obtain ⟨g, hgK, hgq, hgM⟩ := hasMarkedExtensions_pointStar (q := q) x.1
    x.2.exists_point.choose_spec t p R (fst L T) f
    (by
      rw [Category.assoc, hfN]
      ext d y
      rfl) (by
      rintro ⟨⟨s, y⟩, hsy⟩ (⟨-, y', hy'⟩ | h')
      swap
      · exact absurd h'.1 (Set.notMem_empty _)
      obtain rfl : y = (L ⊗ T).σ 0 y' := hy'
      rcases Star.edge_cases s with ⟨o, rfl⟩ | ⟨j, rfl⟩
      · have ho : (o, y') ∈ K.obj (op ⦋0⦌) := by
          have h := K.map (SimplexCategory.δ (0 : Fin 2)).op hsy
          exact (Prod.ext (δ_comp_σ_self_apply (0 : Fin 1) o)
            (δ_comp_σ_self_apply (0 : Fin 1) y') :
              (Star.{u} 2 ⊗ (L ⊗ T)).δ 0
                ((Star.{u} 2).σ 0 o, (L ⊗ T).σ 0 y') = (o, y')) ▸ h
        refine (congrArg (IsCoCartesianEdge q) ?_).mpr
          (isCoCartesianEdge_σ hq.1 (f.app _ ⟨(o, y'), ho⟩))
        exact σ_naturality_apply f 0 ⟨(o, y'), ho⟩
      · refine hray j y' (((Subcomplex.mem_unionProd_iff _ _ _).1 hsy).resolve_right fun hp => ?_)
          (hKN _ _ hsy)
        simp only [Star.points, Subfunctor.iSup_obj, Set.mem_iUnion] at hp
        obtain ⟨k, φ, hk⟩ := hp
        exact Option.some_ne_none _ ((congrArg (fun s => Star.vertexAt s 0) hk :).trans rfl))
  refine ⟨g, hgq.trans (by ext d y; rfl), fun d s hs => ?_,
    fun j y => hgM _ (Or.inl ⟨Set.mem_univ _, y, rfl⟩)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hgK d) ⟨s, hs⟩).trans
    (congrArg (fN.app d) (Subtype.ext rfl))

/-- **Star actions extend from a full part with a strongly initial vertex.** -/
theorem hasExtensions_starAction [IsSymmetricMonoidal q] [Quasicategory L]
    (hz : IsStronglyInitial z) (hPz : P z)
    (b : L ⟶ V)
    (hb : b ≫ q = lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 L) ≫ smallProj t p) :
    HasExtensions q (starPart.ι ▷ L ≫ smallProj t p)
      ((starPart.{u} : SSet.{u}) ◁ (L.fullSubcomplex_o P).ι)
      (IsStarAction q b) (IsStarAction q ((L.fullSubcomplex_o P).ι ≫ b))
      (lift (SSet.const (starVertex smallModule)) (𝟙 L))
      (lift (SSet.const (starVertex smallModule)) (𝟙 _)) (L.fullSubcomplex_o P).ι b := by
  intro T₀ T i _ f₀ f₁ h₀q h₁q hc hm₀ hm₁ hP₀ hP₁
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let Z : SSet.{u} := (starPart.{u} : SSet.{u})
  let U : L.Subcomplex := L.fullSubcomplex_o P
  let v : Z ⊗ (L ⊗ T) ⟶ NFin.{u} := Z ◁ fst L T ≫ starPart.ι ▷ L ≫ smallProj t p
  have hi : ∀ d, Function.Injective (i.app d) := fun d => (mono_iff_injective _).1 inferInstance
  let u₁ : Z ⊗ (L ⊗ T₀) ⟶ Z ⊗ (L ⊗ T) := Z ◁ (L ◁ i)
  let u₂ : Z ⊗ ((U : SSet.{u}) ⊗ T) ⟶ Z ⊗ (L ⊗ T) := Z ◁ (U.ι ▷ T)
  have : Mono u₁ := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun a c e => Prod.ext (congrArg Prod.fst e :)
      (Prod.ext (congrArg (·.2.1) e :) (hi d (congrArg (·.2.2) e :)))
  have : Mono u₂ := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun a c e => Prod.ext (congrArg Prod.fst e :)
      (Prod.ext (Subtype.ext (congrArg (·.2.1) e :)) (congrArg (·.2.2) e :))
  obtain ⟨fA, hfA₁, hfA₂⟩ := exists_map_on_union u₁ u₂
    ((α_ Z L T₀).inv ≫ f₀) ((α_ Z (U : SSet.{u}) T).inv ≫ f₁) (by
      rintro d ⟨s, a, t₀⟩ ⟨s', ⟨a', ha⟩, t'⟩ e
      obtain rfl : s = s' := (congrArg Prod.fst e :)
      obtain rfl : a = a' := (congrArg (·.2.1) e :)
      obtain rfl : i.app d t₀ = t' := (congrArg (·.2.2) e :)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d)
        (((s, ⟨a, ha⟩), t₀) : ((Z ⊗ (U : SSet.{u})) ⊗ T₀).obj d))
  let A : (Z ⊗ (L ⊗ T)).Subcomplex := Subcomplex.range u₁ ⊔ Subcomplex.range u₂
  let R : (L ⊗ T).Subcomplex := Subcomplex.range (L ◁ i) ⊔ Subcomplex.range (U.ι ▷ T)
  have hAR : ∀ {d} (s : Z.obj d) (y : (L ⊗ T).obj d), (s, y) ∈ A.obj d ↔ y ∈ R.obj d :=
    fun {d} s y => ⟨fun h => h.imp (fun ⟨a, ha⟩ => ⟨a.2, (congrArg Prod.snd ha :)⟩)
      fun ⟨a, ha⟩ => ⟨a.2, (congrArg Prod.snd ha :)⟩,
      fun h => h.imp (fun ⟨a, ha⟩ => ⟨(s, a), Prod.ext rfl ha⟩)
      fun ⟨a, ha⟩ => ⟨(s, a), Prod.ext rfl ha⟩⟩
  have hfAq : fA ≫ q = A.ι ≫ v := by
    ext d ⟨y, ⟨⟨s, a, c⟩, rfl⟩ | ⟨⟨s, a, c⟩, rfl⟩⟩
    · exact (congrArg (q.app d) (hfA₁ d (s, a, c) _)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app h₀q d) (((s, a), c) : ((Z ⊗ L) ⊗ T₀).obj d))
    · exact (congrArg (q.app d) (hfA₂ d (s, a, c) _)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app h₁q d) (((s, a), c) : ((Z ⊗ (U : SSet.{u})) ⊗ T).obj d))
  -- the lines
  let wl : SmallFamily.{u} → (L ⊗ T ⟶ Z ⊗ (L ⊗ T)) := fun x =>
    lift (SSet.const (starVertex x)) (𝟙 _)
  choose gl hglq hglU hgli hgle hglm using fun x : {x : SmallFamily.{u} // ¬IsMixed x} =>
    exists_starLine_extension t p hz hPz b hb i f₀ f₁ h₀q h₁q hc hm₀ hm₁ hP₀ hP₁ x.1 x.2
  have hglA : ∀ x d y (h : (wl x.1).app d y ∈ A.obj d),
      (gl x).app d y = fA.app d ⟨_, h⟩ := by
    intro x d y h
    rcases id h with ⟨⟨s, a, c⟩, hy⟩ | ⟨⟨s, a, c⟩, hy⟩
    · obtain rfl : (L ◁ i).app d (a, c) = y := (congrArg Prod.snd hy :)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hgli x) d)
        ((a, c) : (L ⊗ T₀).obj d)).trans ?_
      exact (hfA₁ d ((SSet.const (starVertex x.1) : L ⊗ T₀ ⟶ Z).app d (a, c), a, c)
        (Or.inl ⟨_, rfl⟩)).symm.trans (congrArg (fA.app d) (Subtype.ext rfl))
    · obtain rfl : (U.ι ▷ T).app d (a, c) = y := (congrArg Prod.snd hy :)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hglU x) d)
        ((a, c) : ((U : SSet.{u}) ⊗ T).obj d)).trans ?_
      exact (hfA₂ d ((SSet.const (starVertex x.1) : (U : SSet.{u}) ⊗ T ⟶ Z).app d (a, c), a, c)
        (Or.inr ⟨_, rfl⟩)).symm.trans (congrArg (fA.app d) (Subtype.ext rfl))
  let N : (Z ⊗ (L ⊗ T)).Subcomplex :=
    A ⊔ ⨆ x : {x : SmallFamily.{u} // ¬IsMixed x}, Subcomplex.range (wl x.1)
  have hN : ∀ {d} {y : (Z ⊗ (L ⊗ T)).obj d}, y ∈ N.obj d →
      y ∈ A.obj d ∨ ∃ (x : {x : SmallFamily.{u} // ¬IsMixed x}) (a : (L ⊗ T).obj d),
        (wl x.1).app d a = y := fun {d y} h =>
    h.imp id fun h => by
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
      exact h
  have hlN : ∀ (x : {x : SmallFamily.{u} // ¬IsMixed x}) d a, (wl x.1).app d a ∈ N.obj d :=
    fun x d a => Or.inr (by
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨x, a, rfl⟩)
  have hwl : ∀ (x x' : SmallFamily.{u}) d (a a' : (L ⊗ T).obj d),
      (wl x).app d a = (wl x').app d a' → x = x' ∧ a = a' := fun x x' d a a' e => by
    refine ⟨?_, congrArg Prod.snd e⟩
    have e₁ : (SSet.const (starVertex x) : L ⊗ T ⟶ Z).app d a =
        (SSet.const (starVertex x') : L ⊗ T ⟶ Z).app d a' := congrArg Prod.fst e
    exact ((const_starVertex_obj x a 0).symm.trans
      (congrArg (fun s : Z.obj d => (s.1 : ComposableArrows _ _).obj 0) e₁)).trans
        (const_starVertex_obj x' a' 0)
  obtain ⟨fN, hfNA, hfNl⟩ := Squares.exists_desc_family (ι := {x : SmallFamily.{u} // ¬IsMixed x})
    (W := fun _ => L ⊗ T) A N le_sup_left (fun x => wl x.1) fA gl
    hlN (fun d y hy hyA => (hN hy).resolve_left hyA) hglA (fun x x' d a a' e _ => by
      obtain ⟨h, rfl⟩ := hwl x.1 x'.1 d a a' e
      obtain rfl : x = x' := Subtype.ext h
      rfl)
  have hfNq : fN ≫ q = N.ι ≫ v := by
    ext d ⟨y, hy⟩
    rcases hN hy with hA | ⟨x, a, rfl⟩
    · exact (congrArg (q.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfNA d) ⟨y, hA⟩)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hfAq d) ⟨y, hA⟩)
    · exact (congrArg (q.app d) (hfNl x d a)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hglq x) d) a)
  -- the stars
  let ws : {x : SmallFamily.{u} // IsMixed x} → (Star.{u} 2 ⊗ (L ⊗ T) ⟶ Z ⊗ (L ⊗ T)) := fun x =>
    toStarPart x ▷ (L ⊗ T)
  let K : (Star.{u} 2 ⊗ (L ⊗ T)).Subcomplex := (Star.points Star.leaf).unionProd R
  have hKN : ∀ x d s, s ∈ K.obj d → (ws x).app d s ∈ N.obj d := by
    rintro x d ⟨s, y⟩ hs
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hs with hy | hp
    · exact Or.inl ((hAR _ y).2 hy)
    · simp only [Star.points, Subfunctor.iSup_obj, Set.mem_iUnion] at hp
      obtain ⟨j, ⟨φ, rfl⟩⟩ := hp
      have e : (ws x).app d ((SSet.const (Star.leaf j) : L ⊗ T ⟶ Star.{u} 2).app d y, y) =
          (wl (starTarget x.1 j)).app d y :=
        Prod.ext (toStarPart_const x (pointStar_leaf x.1 _ j) y) rfl
      refine (congrArg (fun s => (ws x).app d (s, y) ∈ N.obj d)
        (Star.simplex_ext fun k => rfl)).mpr (e ▸ hlN ⟨_, not_isMixed_starTarget x.1 j⟩ d y)
  have hNK : ∀ x d s, (ws x).app d s ∈ N.obj d → s ∈ K.obj d := by
    rintro x d ⟨s, y⟩ hs
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases hN hs with hA | ⟨x', a, e⟩
    · exact Or.inl ((hAR _ y).1 hA)
    · refine Or.inr (mem_points_leaf s fun h₀ => x'.2 ?_)
      have e₀ : x'.1 = x.1 := ((congrArg
        (fun y : (Z ⊗ (L ⊗ T)).obj d => (y.1.1 : ComposableArrows _ _).obj 0) e :).trans
          (toStarPart_obj x s 0)).trans (by rw [h₀]; rfl)
      exact e₀ ▸ x.2
  have hray : ∀ x (j : Fin 2) (y : (L ⊗ T) _⦋0⦌), (L ⊗ T).σ 0 y ∈ R.obj (op ⦋1⦌) → ∀ h,
      IsCoCartesianEdge q (fN.app _
        ⟨((toStarPart x).app _ (Star.rayEdge j).edge, (L ⊗ T).σ 0 y), h⟩) := by
    intro x j y' hy h
    let r := (toStarPart x).app _ (Star.rayEdge j).edge
    rcases hy with ⟨⟨a, c⟩, hac⟩ | ⟨⟨a, c⟩, hac⟩
    · obtain rfl : a = L.σ 0 y'.1 := (congrArg Prod.fst hac :)
      have hic : i.app _ c = T.σ 0 y'.2 := (congrArg Prod.snd hac :)
      obtain ⟨c₀, rfl⟩ : ∃ c₀, T₀.σ 0 c₀ = c := ⟨T₀.δ 0 c, hi _ (by
        rw [σ_naturality_apply, δ_naturality_apply, hic]
        exact congrArg (T.σ 0) (δ_comp_σ_self_apply (0 : Fin 1) y'.2))⟩
      refine (congrArg (IsCoCartesianEdge q) ?_).mp ((hP₀ c₀).ray x j y'.1)
      refine Eq.trans (congrArg (f₀.app (op ⦋1⦌)) (Prod.ext rfl
        (InfinityCat.const_app_one (A := Z ⊗ L) c₀ (r, L.σ 0 y'.1)) :
          ((r, L.σ 0 y'.1), (SSet.const c₀ : Z ⊗ L ⟶ T₀).app _ (r, L.σ 0 y'.1)) =
            ((r, L.σ 0 y'.1), T₀.σ 0 c₀))) ?_
      refine (hfA₁ _ (r, L.σ 0 y'.1, T₀.σ 0 c₀) (Or.inl ⟨_, rfl⟩)).symm.trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hfNA _) ⟨_, _⟩).symm.trans ?_
      exact congrArg (fN.app _) (Subtype.ext (Prod.ext rfl hac))
    · have ha : y'.1 ∈ U.obj (op ⦋0⦌) := by
        have h := U.map (SimplexCategory.δ (0 : Fin 2)).op a.2
        rw [show a.1 = L.σ 0 y'.1 from (congrArg Prod.fst hac :)] at h
        exact (δ_comp_σ_self_apply (0 : Fin 1) y'.1) ▸ h
      obtain rfl : a = (U : SSet.{u}).σ 0 ⟨y'.1, ha⟩ := Subtype.ext (congrArg Prod.fst hac :)
      obtain rfl : c = T.σ 0 y'.2 := (congrArg Prod.snd hac :)
      refine (congrArg (IsCoCartesianEdge q) ?_).mp ((hP₁ y'.2).ray x j ⟨y'.1, ha⟩)
      refine Eq.trans (congrArg (f₁.app (op ⦋1⦌)) (Prod.ext rfl
        (InfinityCat.const_app_one (A := Z ⊗ (U : SSet.{u})) y'.2
          (r, (U : SSet.{u}).σ 0 ⟨y'.1, ha⟩)) : ((r, (U : SSet.{u}).σ 0 ⟨y'.1, ha⟩),
          (SSet.const y'.2 : Z ⊗ (U : SSet.{u}) ⟶ T).app _ (r, _)) =
            ((r, (U : SSet.{u}).σ 0 ⟨y'.1, ha⟩), T.σ 0 y'.2))) ?_
      refine (hfA₂ _ (r, (U : SSet.{u}).σ 0 ⟨y'.1, ha⟩, T.σ 0 y'.2)
        (Or.inr ⟨_, rfl⟩)).symm.trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hfNA _) ⟨_, _⟩).symm.trans ?_
      exact congrArg (fN.app _) (Subtype.ext (Prod.ext rfl hac))
  choose gs hgsq hgsK hgse using fun x =>
    exists_star_extension t p x R N fN hfNq (hKN x) (hray x)
  have hgsN : ∀ x d s (h : (ws x).app d s ∈ N.obj d), (gs x).app d s = fN.app d ⟨_, h⟩ :=
    fun x d s h => hgsK x d s (hNK x d s h)
  obtain ⟨G, hGN, hGs⟩ := Squares.exists_desc_family N ⊤ le_top ws fN gs (fun _ _ _ => trivial)
    (fun d ⟨s, y⟩ _ hN' => by
      rcases s with ⟨s, hs⟩
      rcases id hs with hv | hv
      · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hv
        obtain ⟨x, c, rfl⟩ := hv
        by_cases hx : IsMixed x
        · exact ⟨⟨x, hx⟩, ((SSet.const (Star.centre 2) : L ⊗ T ⟶ Star.{u} 2).app d y, y),
            Prod.ext ((toStarPart_const ⟨x, hx⟩ (pointStar_centre x _) y).trans
              (Subtype.ext rfl)) rfl⟩
        · exact absurd (hlN ⟨x, hx⟩ d y) fun h => hN' ((congrArg (· ∈ N.obj d)
            (Prod.ext (Subtype.ext rfl) rfl)).mpr h)
      · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hv
        obtain ⟨x, a, rfl⟩ := hv
        exact ⟨x, (a, y), rfl⟩)
    hgsN (by
      rintro x x' d ⟨s, y⟩ ⟨s', y'⟩ e hN'
      obtain rfl : y = y' := (congrArg Prod.snd e :)
      have hs : ∀ k, (Star.vertexAt s k).elim x.1 (fun j => starTarget x.1 j.down) =
          (Star.vertexAt s' k).elim x'.1 fun j => starTarget x'.1 j.down := fun k =>
        ((toStarPart_obj x s k).symm.trans (congrArg
          (fun y : (Z ⊗ (L ⊗ T)).obj d => (y.1.1 : ComposableArrows _ _).obj k) e :)).trans
            (toStarPart_obj x' s' k)
      have h₀ : Star.vertexAt s 0 = none := by_contra fun h => hN'
        (hKN x d (s, y) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (mem_points_leaf s h))))
      have h₀' : Star.vertexAt s' 0 = none := by_contra fun h => hN' (e ▸
        hKN x' d (s', y) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (mem_points_leaf s' h))))
      obtain rfl : x = x' := by
        have h := hs 0
        rw [h₀, h₀'] at h
        exact Subtype.ext h
      obtain rfl : s = s' := Star.simplex_ext fun k => injective_starValue x (hs k)
      rfl)
  let G' : Z ⊗ (L ⊗ T) ⟶ V := Subcomplex.lift (𝟙 _) le_top ≫ G
  have hG'A : ∀ {d} (y : (Z ⊗ (L ⊗ T)).obj d) (hy : y ∈ A.obj d),
      G'.app d y = fA.app d ⟨y, hy⟩ := fun {d} y hy =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hGN d) ⟨y, Or.inl hy⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfNA d) ⟨y, hy⟩)
  have hG'l : ∀ (x : {x : SmallFamily.{u} // ¬IsMixed x}) d a,
      G'.app d ((wl x.1).app d a) = (gl x).app d a := fun x d a =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hGN d) ⟨_, hlN x d a⟩).trans (hfNl x d a)
  have hsm : ¬IsMixed smallModule.{u} := fun h => h.2 rfl
  refine ⟨(α_ Z L T).hom ≫ G', ?_, ?_, ?_, ?_, fun c => ⟨?_, fun x hx e => ?_, fun x j h => ?_⟩⟩
  · ext d ⟨⟨s, a⟩, c⟩
    change q.app d (G'.app d (s, a, c)) = v.app d (s, a, c)
    by_cases hy : ((s, a, c) : (Z ⊗ (L ⊗ T)).obj d) ∈ N.obj d
    · exact (congrArg (q.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hGN d) ⟨_, hy⟩)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hfNq d) ⟨_, hy⟩)
    · rcases id s.2 with hv | hv <;> simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hv
      · obtain ⟨x, o, hs⟩ := hv
        by_cases hx : IsMixed x
        · obtain hs' : (toStarPart ⟨x, hx⟩).app d ((SSet.const (Star.centre 2) :
              L ⊗ T ⟶ Star.{u} 2).app d (a, c)) = s :=
            (toStarPart_const (W := L ⊗ T) ⟨x, hx⟩ (pointStar_centre x _) (a, c)).trans
              (Subtype.ext hs)
          subst hs'
          exact (congrArg (q.app d) (hGs ⟨x, hx⟩ d (_, a, c))).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (hgsq ⟨x, hx⟩) d) _)
        · obtain hs' : (SSet.const (starVertex x) : L ⊗ T ⟶ Z).app d (a, c) = s :=
            Subtype.ext hs
          subst hs'
          exact absurd (hlN ⟨x, hx⟩ d (a, c)) hy
      · obtain ⟨x, o, hs⟩ := hv
        obtain rfl : (toStarPart x).app d o = s := Subtype.ext hs
        exact (congrArg (q.app d) (hGs x d (o, a, c))).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (hgsq x) d) _)
  · ext d ⟨⟨s, a⟩, c⟩
    exact (hG'A _ (Or.inr ⟨(s, a, c), rfl⟩)).trans (hfA₂ d (s, a, c) _)
  · ext d ⟨⟨s, a⟩, c⟩
    exact (hG'A _ (Or.inl ⟨(s, a, c), rfl⟩)).trans (hfA₁ d (s, a, c) _)
  · rw [← hglm ⟨_, hsm⟩ rfl]
    ext d ⟨a, c⟩
    exact (hG'l ⟨_, hsm⟩ d (a, c) :)
  · ext d a
    refine (hG'l ⟨_, hsm⟩ d (a, (SSet.const c : L ⟶ T).app d a)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hglm ⟨_, hsm⟩ rfl) d) _
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hgle ⟨x, fun h => h.1 hx⟩ hx e c)
    refine Eq.trans ?_ (hG'l ⟨x, fun h => h.1 hx⟩ _ (e, T.σ 0 c))
    exact congrArg (G'.app (op ⦋1⦌)) (Prod.ext
      (InfinityCat.const_app_one (A := L ⊗ T) (starVertex x) (e, T.σ 0 c)).symm
      (Prod.ext rfl (InfinityCat.const_app_one (A := Z ⊗ L) c (Z.σ 0 (starVertex x), e))))
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hgse x j (h, c))
    refine Eq.trans ?_ (hGs x _ ((Star.rayEdge j).edge, L.σ 0 h, T.σ 0 c))
    exact congrArg (G'.app (op ⦋1⦌)) (Prod.ext rfl
      (Prod.ext rfl (InfinityCat.const_app_one (A := Z ⊗ L) c
        ((toStarPart x).app _ (Star.rayEdge j).edge, L.σ 0 h))))

end FieldTheoryResults.DefectTriple

end
