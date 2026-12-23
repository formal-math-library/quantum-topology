import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteComparison
import Canon.Lemmas.InfinityCat.BaseProductFibres
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.InfinityCat.RestrictsPullback

/-!
# Comparison with a product along an operation

Let `μ` be an operation of `R` on itself whose two shears are bijective on components, `a : J ⟶ R`
a map that is a weak equivalence over discrete algebras and `b : O ⟶ R` one from a prestack with
weakly contractible fibres there.  If over `T ⊕ N[m]`, `m ≥ 1`, the components of `J` inject into
those over `T` and `b` identifies the components of `O` with those of `R` that lead to its image
over `T`, then `(j, o) ↦ μ (a j, b o)` is an equivalence from the product over animated algebras.

## Main results

* `InfinityCat.bijective_mapπ₀_translated`: components over one vertex.
* `DerivedGeometry.IsPostnikovLocal.baseProd`: products over the base.
* `DerivedGeometry.isEquivalenceOver_translated`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations hoObj)

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} {J O R : Over B}

/-- The product of two maps, followed by an operation of the target. -/
abbrev translated (μ : baseProd R R ⟶ R) (a : J ⟶ R) (b : O ⟶ R) : baseProd J O ⟶ R :=
  baseProd.lift (baseProd.fst J O ≫ a) (baseProd.snd J O ≫ b) ≫ μ

variable {μ : baseProd R R ⟶ R} {a : J ⟶ R} {b : O ⟶ R}

/-- A weakly contractible simplicial set has one component. -/
theorem nonempty_unique_π₀_of_isWeakEquivalence_toUnit {X : SSet.{u}}
    (h : HigherCat.IsWeakEquivalence (toUnit X)) : Nonempty (Unique (SSet.π₀ X)) := by
  obtain ⟨c, -⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk (X := (𝟙_ SSet.{u})) PUnit.unit)
  refine ⟨{ default := c, uniq := fun d => ?_ }⟩
  induction c using SSet.π₀.rec with
  | mk x => induction d using SSet.π₀.rec with
    | mk y => exact HigherCat.π₀_mk_eq_of_isWeakEquivalence_toUnit h y x

/-- The translated map on the components of a fibre, through the pairs in the target. -/
theorem exists_mapπ₀_translated (v : B _⦋0⦌)
    (c : SSet.π₀ (pullback (baseProd J O).hom (SSet.const (X := Δ[0]) v))) :
    ∃ d : SSet.π₀ (pullback (baseProd R R).hom (SSet.const (X := Δ[0]) v)),
      SSet.mapπ₀ (overFibreMap (baseProd.fst R R) v) d =
          SSet.mapπ₀ (overFibreMap a v) (SSet.mapπ₀ (overFibreMap (baseProd.fst J O) v) c) ∧
        SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) d =
          SSet.mapπ₀ (overFibreMap b v) (SSet.mapπ₀ (overFibreMap (baseProd.snd J O) v) c) ∧
        SSet.mapπ₀ (overFibreMap μ v) d =
          SSet.mapπ₀ (overFibreMap (translated μ a b) v) c := by
  refine ⟨SSet.mapπ₀ (overFibreMap
    (baseProd.lift (baseProd.fst J O ≫ a) (baseProd.snd J O ≫ b)) v) c, ?_, ?_, ?_⟩ <;>
  simp only [← SSet.mapπ₀_comp_apply, ← pathFibreProduct.overFibreMap_comp_eq,
    baseProd.lift_fst, baseProd.lift_snd]

section Components

variable {v w : B _⦋0⦌}

/-- Translation is bijective on components over a vertex where `a` is and `O` is connected. -/
theorem bijective_mapπ₀_translated_of_connected
    (hμ₂ : Function.Bijective fun c =>
      (SSet.mapπ₀ (overFibreMap μ v) c, SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) c))
    (ha : Function.Bijective (SSet.mapπ₀ (overFibreMap a v)))
    [Unique (SSet.π₀ (pullback O.hom (SSet.const (X := Δ[0]) v)))] :
    Function.Bijective (SSet.mapπ₀ (overFibreMap (translated μ a b) v)) := by
  refine ⟨fun c c' h => ?_, fun r => ?_⟩
  · obtain ⟨d, h₁, h₂, h₃⟩ := exists_mapπ₀_translated (μ := μ) (a := a) (b := b) v c
    obtain ⟨d', h₁', h₂', h₃'⟩ := exists_mapπ₀_translated (μ := μ) (a := a) (b := b) v c'
    obtain rfl : d = d' := hμ₂.1 (Prod.ext (h₃.trans (h.trans h₃'.symm))
      (h₂.trans ((congrArg _ (Subsingleton.elim _ _)).trans h₂'.symm)))
    exact (baseProd.bijective_mapπ₀ v).1
      (Prod.ext (ha.1 (h₁.symm.trans h₁')) (Subsingleton.elim _ _))
  · obtain ⟨d, hd⟩ := hμ₂.2 (r, SSet.mapπ₀ (overFibreMap b v)
      (default : SSet.π₀ (pullback O.hom (SSet.const (X := Δ[0]) v))))
    obtain ⟨j, hj⟩ := ha.2 (SSet.mapπ₀ (overFibreMap (baseProd.fst R R) v) d)
    obtain ⟨c, hc⟩ := (baseProd.bijective_mapπ₀ (J := J) (O := O) v).2 (j, default)
    obtain ⟨d', h₁, h₂, h₃⟩ := exists_mapπ₀_translated (μ := μ) (a := a) (b := b) v c
    obtain rfl : d' = d := (baseProd.bijective_mapπ₀ v).1
      (Prod.ext (h₁.trans ((congrArg _ (congrArg Prod.fst hc)).trans hj))
        (h₂.trans ((congrArg _ (congrArg Prod.snd hc)).trans (congrArg Prod.snd hd).symm)))
    exact ⟨c, h₃.symm.trans (congrArg Prod.fst hd)⟩

variable [SSet.Quasicategory B]

/-- **Components over a vertex over one where translation is bijective.**  The points of `J` are
determined by their transports and `b` identifies the components of `O` with those of `R` leading
to its image. -/
theorem bijective_mapπ₀_translated (hJ : leftFibrations J.hom) (hO : leftFibrations O.hom)
    (hR : leftFibrations R.hom) (hμ₁ : ∀ x, Function.Bijective fun c =>
      (SSet.mapπ₀ (overFibreMap (baseProd.fst R R) x) c, SSet.mapπ₀ (overFibreMap μ x) c))
    {s : hoObj v ⟶ hoObj w} {t : hoObj w ⟶ hoObj v} (hts : t ≫ s = 𝟙 _)
    (hw : Function.Bijective (SSet.mapπ₀ (overFibreMap (translated μ a b) w)))
    (hs : ∀ x x' y, Transports (W := J) s x y → Transports s x' y →
      SSet.π₀.mk x = SSet.π₀.mk x')
    (hb : Function.Injective (SSet.mapπ₀ (overFibreMap b v)))
    (hb' : ∀ r o, Transports s r ((overFibreMap b w).app _ o) →
      ∃ o', SSet.π₀.mk ((overFibreMap b v).app _ o') = SSet.π₀.mk r) :
    Function.Bijective (SSet.mapπ₀ (overFibreMap (translated μ a b) v)) := by
  have hP := baseProd.leftFibrations_hom hJ hO
  have hRR := baseProd.leftFibrations_hom hR hR
  constructor
  · intro c c' h
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective c'
    obtain ⟨y, hy⟩ := Transports.exists_right hP s z
    obtain ⟨y', hy'⟩ := Transports.exists_right hP s z'
    have hyy : SSet.π₀.mk y = SSet.π₀.mk y' := hw.1 <| by
      simp only [SSet.mapπ₀_mk] at h ⊢
      exact (hy.map _).π₀_mk_eq hR ((hy'.map _).congr hR h.symm rfl)
    have hfst := congrArg (SSet.mapπ₀ (overFibreMap (baseProd.fst J O) w)) hyy
    simp only [SSet.mapπ₀_mk] at hfst
    have hj := hs _ _ _ (hy.map (baseProd.fst J O))
      ((hy'.map (baseProd.fst J O)).congr hJ rfl hfst.symm)
    obtain ⟨d, h₁, h₂, h₃⟩ := exists_mapπ₀_translated (μ := μ) (a := a) (b := b) v (SSet.π₀.mk z)
    obtain ⟨d', h₁', h₂', h₃'⟩ :=
      exists_mapπ₀_translated (μ := μ) (a := a) (b := b) v (SSet.π₀.mk z')
    simp only [SSet.mapπ₀_mk] at h₁ h₁'
    obtain rfl : d = d' := (hμ₁ v).1 (Prod.ext
      (h₁.trans ((congrArg (SSet.mapπ₀ (overFibreMap a v)) hj).trans h₁'.symm))
      (h₃.trans (h.trans h₃'.symm)))
    refine (baseProd.bijective_mapπ₀ v).1 (Prod.ext ?_ (hb (h₂.symm.trans h₂')))
    simpa only [SSet.mapπ₀_mk] using hj
  · intro r
    obtain ⟨r, rfl⟩ := SSet.π₀.mk_surjective r
    obtain ⟨y, hy⟩ := Transports.exists_right hR s r
    obtain ⟨c, hc⟩ := hw.2 (SSet.π₀.mk y)
    obtain ⟨y₀, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨z, hz⟩ := Transports.exists_left hP hts y₀
    -- divide by the point of `J`
    obtain ⟨d, hd⟩ := (hμ₁ v).2 (SSet.mapπ₀ (overFibreMap a v)
      (SSet.mapπ₀ (overFibreMap (baseProd.fst J O) v) (SSet.π₀.mk z)), SSet.π₀.mk r)
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective d
    obtain ⟨q, hq⟩ := Transports.exists_right hRR s p
    obtain ⟨d₀, h₁, h₂, h₃⟩ :=
      exists_mapπ₀_translated (μ := μ) (a := a) (b := b) w (SSet.π₀.mk y₀)
    simp only [SSet.mapπ₀_mk] at h₁ h₂
    have hd₁ := congrArg Prod.fst hd
    have hd₂ := congrArg Prod.snd hd
    simp only [SSet.mapπ₀_mk] at hd₁ hd₂
    obtain rfl : SSet.π₀.mk q = d₀ := (hμ₁ w).1 (Prod.ext
      (((hq.map (baseProd.fst R R)).congr hR hd₁ rfl).π₀_mk_eq hR
        ((hz.map (baseProd.fst J O)).map a) |>.trans h₁.symm)
      (((hq.map μ).congr hR hd₂ rfl).π₀_mk_eq hR hy |>.trans (hc.symm.trans h₃.symm)))
    simp only [SSet.mapπ₀_mk] at h₂
    obtain ⟨o, ho⟩ := hb' _ ((overFibreMap (baseProd.snd J O) w).app _ y₀)
      ((hq.map (baseProd.snd R R)).congr hR rfl h₂)
    obtain ⟨c, hc'⟩ := (baseProd.bijective_mapπ₀ v).2
      (SSet.π₀.mk ((overFibreMap (baseProd.fst J O) v).app _ z), SSet.π₀.mk o)
    obtain ⟨d', g₁, g₂, g₃⟩ := exists_mapπ₀_translated (μ := μ) (a := a) (b := b) v c
    obtain rfl : d' = SSet.π₀.mk p := (baseProd.bijective_mapπ₀ v).1 (Prod.ext
      (g₁.trans ((congrArg _ (congrArg Prod.fst hc')).trans hd₁.symm))
      (g₂.trans ((congrArg _ (congrArg Prod.snd hc')).trans ho)))
    exact ⟨c, g₃.symm.trans hd₂⟩

end Components

end InfinityCat

namespace DerivedGeometry

open InfinityCat DGQuotient SquareZeroIdeals InfinityCat.LeftLocalization

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {J O R : Over (animatedAlgebras k : SSet.{u + 1})}

omit [Algebra ℚ k] in
/-- Locality along a cone passes to products over the base. -/
theorem isLocalAlong_baseProd {K K' : Over (animatedAlgebras k : SSet.{u + 1})} (i : K ⟶ K')
    [Mono i.left] (hJ : leftFibrations J.hom) (hO : leftFibrations O.hom)
    (hiJ : SSet.IsLocalAlong i J) (hiO : SSet.IsLocalAlong i O) :
    SSet.IsLocalAlong i (baseProd J O) := by
  have := animatedAlgebras.quasicategory k
  have hB : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hO' : Over.mk (O.hom ≫ 𝟙 _) = O := by rw [Category.comp_id]; rfl
  have h := Restricts.pullback (Over.homMk J.hom (Category.comp_id _) :
      J ⟶ Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) hJ hJ hB O.hom
    ((SSet.restricts_iff_isLocalAlong hJ i).2 hiJ)
    (restricts_of_rlp _ (MorphismProperty.rlp_of_isIso _ (𝟙 _)))
    (by
      change Restricts i (Over.mk (O.hom ≫ 𝟙 _))
      rw [hO']
      exact (SSet.restricts_iff_isLocalAlong hO i).2 hiO)
  refine (SSet.restricts_iff_isLocalAlong
    (baseProd.leftFibrations_hom hJ hO) i).1 ?_
  have e : Over.mk (pullback.snd J.hom O.hom ≫ O.hom ≫ 𝟙 _) = InfinityCat.baseProd J O := by
    rw [Category.comp_id]
  exact e ▸ h

/-- Products over the base of Postnikov local left fibrations are Postnikov local. -/
theorem IsPostnikovLocal.baseProd (hJ : leftFibrations J.hom) (hO : leftFibrations O.hom)
    (hlJ : IsPostnikovLocal J) (hlO : IsPostnikovLocal O) :
    IsPostnikovLocal (InfinityCat.baseProd J O) where
  tower A hA hs :=
    have := mono_coneInclusion (postnikovCone hA)
    ⟨isLocalAlong_baseProd _ hJ hO (hlJ.tower A hA hs).1 (hlO.tower A hA hs).1, fun n =>
      have := mono_coneInclusion (postnikovSquareZero hA n).squareCone
      isLocalAlong_baseProd _ hJ hO ((hlJ.tower A hA hs).2 n) ((hlO.tower A hA hs).2 n)⟩
  split T _ _ N _ _ _ _ _ _ m :=
    have := mono_coneInclusion (splitSquareZero k T N m).squareCone
    isLocalAlong_baseProd _ hJ hO (hlJ.split T N m) (hlO.split T N m)

/-- **Equivalences from products along an operation.** -/
theorem isEquivalenceOver_translated (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hJ : leftFibrations J.hom) (hO : leftFibrations O.hom) (hR : leftFibrations R.hom)
    (hlJ : IsPostnikovLocal J) (hlO : IsPostnikovLocal O) (hlR : IsPostnikovLocal R)
    (μ : baseProd R R ⟶ R) (a : J ⟶ R) (b : O ⟶ R)
    (hμ₁ : ∀ x, Function.Bijective fun c =>
      (SSet.mapπ₀ (overFibreMap (baseProd.fst R R) x) c, SSet.mapπ₀ (overFibreMap μ x) c))
    (hμ₂ : ∀ x, Function.Bijective fun c =>
      (SSet.mapπ₀ (overFibreMap μ x) c, SSet.mapπ₀ (overFibreMap (baseProd.snd R R) x) c))
    (ha : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap a (resolvedPoint B)))
    (hJd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      ∀ z : Δ[0] ⟶ algebraFibre J B,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (hOd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre O B)))
    (hJπ : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ) x x' y,
      Transports (W := J) (resolvedClass
        (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x y →
      Transports (resolvedClass
        (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x' y →
      SSet.π₀.mk x = SSet.π₀.mk x')
    (hb : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ),
      Function.Injective
          (SSet.mapπ₀ (overFibreMap b (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))) ∧
        ∀ r o, Transports (resolvedClass
            (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) r
            ((overFibreMap b _).app _ o) →
          ∃ o', SSet.π₀.mk
            ((overFibreMap b (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))).app _ o') =
              SSet.π₀.mk r) :
    IsEquivalenceOver (baseProd J O).hom R.hom (translated μ a b).left := by
  have := animatedAlgebras.quasicategory k
  have hP := baseProd.leftFibrations_hom hJ hO
  have hlP : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      ∀ z : Δ[0] ⟶ algebraFibre (baseProd J O) B,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := fun B hB => by
    have := kanComplex_fibre_of_leftFibration hP (resolvedPoint B)
    have := kanComplex_fibre_of_leftFibration hJ (resolvedPoint B)
    exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence
      (baseProd.isWeakEquivalence_overFibreMap_fst hJ hO _ (hOd B hB)) (hJd B hB)
  have hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap (translated μ a b) (resolvedPoint B)) :=
    fun B hB => by
    have := kanComplex_fibre_of_leftFibration hP (resolvedPoint B)
    have := kanComplex_fibre_of_leftFibration hJ (resolvedPoint B)
    have := kanComplex_fibre_of_leftFibration hR (resolvedPoint B)
    have := kanComplex_fibre_of_leftFibration hO (resolvedPoint B)
    have := (nonempty_unique_π₀_of_isWeakEquivalence_toUnit (hOd B hB)).some
    refine HigherCat.isWeakEquivalence_of_bijective_mapπ₀_of_loops _
      (bijective_mapπ₀_translated_of_connected (hμ₂ _) (ha B hB).bijective_mapπ₀) fun x => ?_
    refine (HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' (ha B hB) (hJd B hB) _) ?_)
    rw [show HigherCat.pathsMap (overFibreMap (translated μ a b) (resolvedPoint B)) x x ≫
      toUnit _ = toUnit _ from toUnit_unique _ _]
    exact hlP B hB x
  refine isEquivalenceOver_of_discretePoints hT hP hR (translated μ a b)
    (hlJ.baseProd hJ hO hlO) hlR hd hlP fun T _ _ N _ _ _ _ _ _ n => ?_
  let S := splitSquareZero k T N (n + 1 : ℕ)
  have hQ := splitSquareZero_quotient_discrete k T N (n + 1 : ℕ)
  refine bijective_mapπ₀_translated hJ hO hR hμ₁ (s := resolvedClass
      (commQuotientMap S.isDGIdeal_ann)) (t := resolvedClass (splitSection k T N (n + 1 : ℕ))) ?_
    (hd _ hQ).bijective_mapπ₀ (hJπ T N n) (hb T N n).1 (hb T N n).2
  rw [← resolvedClass_comp]
  refine (congrArg resolvedClass (splitSection_commQuotientMap k T N _)).trans ?_
  -- an invertible idempotent is the identity
  obtain ⟨h, h₁, -⟩ := exists_inv_resolvedClass (fun i hi => hQ i hi.ne) (fun i hi => hQ i hi.ne)
    (𝟙 (commQuotient S.isDGIdeal_ann)) (fun q => ⟨q, rfl⟩)
    fun a ha _ => ⟨0, map_zero _, (map_zero _).trans ha.symm⟩
  have h₂ : resolvedClass (𝟙 (commQuotient S.isDGIdeal_ann)) ≫ resolvedClass (𝟙 _) =
      resolvedClass (𝟙 _) :=
    (resolvedClass_comp _ _).symm.trans (congrArg resolvedClass (Category.id_comp _))
  exact (Category.comp_id _).symm.trans ((congrArg (resolvedClass _ ≫ ·) h₁.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) h₂).trans h₁)))

end DerivedGeometry

end
