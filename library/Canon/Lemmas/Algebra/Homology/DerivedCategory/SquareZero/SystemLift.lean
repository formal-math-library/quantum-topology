/-
Lifts of alternating Čech totalisations of functors to systems.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Inclusion
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.Algebra.Homology.AlternatingCech.TotalPreserves
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Lifting

/-!
# Lifts of totalised functors to systems

A functor to systems indexed by finite sets that lifts to two square-zero thickenings gives, by
totalisation, a lift of functors of complexes to the thickenings on complexes.  As a degree of a
total complex is a finite product, the totalisation of a complex is flat in every degree if the
values are.

## Main definitions and results

* `CategoryTheory.AlternatingCech.systemTrans`, `CategoryTheory.AlternatingCech.epi_systemTrans`
* `CategoryTheory.SquareZeroThickening.isFlat_of_sum_eq_id`
* `CategoryTheory.SquareZeroThickening.systemLift`, `isFlat_systemLift`
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] {A : Type u₃} [Category.{v₃} A] [Abelian A] {A' : Type u₄} [Category.{v₄} A']
  [Abelian A'] {Φ : E ⥤ Finset ι ⥤ A} [Φ.Additive] {Φ' : E' ⥤ Finset ι ⥤ A'} [Φ'.Additive]
  {F : E ⥤ E'} [F.Additive] {H : A ⥤ A'} [H.Additive]

/-- The map of totalisations given by a map of systems over functors before and after them. -/
def systemTrans (t : F ⋙ Φ' ⟶ Φ ⋙ (Functor.whiskeringRight _ _ _).obj H) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ totalOn Φ' hU ⟶
      totalOn Φ hU ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ) :=
  (totalOnPrecompIso Φ' hU F).hom ≫ totalOnMap hU t ≫ (totalOnPostcompIso Φ hU H).inv

/-- The typed form of its part in one degree. -/
def systemTransHom (t : F ⋙ Φ' ⟶ Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)
    (K : CochainComplex E ℤ) (n : ℤ) :
    obj ((system Φ').obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) U n ⟶
      H.obj (obj ((system Φ).obj K) U n) :=
  ((systemTrans hU t).app K).f n

/-- It is given by the map of systems on every term. -/
@[reassoc]
theorem systemTransHom_proj (t : F ⋙ Φ' ⟶ Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)
    (K : CochainComplex E ℤ) (n : ℤ) (s : Finset ι) (p : ℤ) :
    systemTransHom hU t K n ≫ H.map (proj ((system Φ).obj K) U n s p) =
      proj ((system Φ').obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) U n s p ≫
        (t.app (K.X p)).app s := by
  let Φ₁ := Φ ⋙ (Functor.whiskeringRight (Finset ι) A A').obj H
  let I : obj ((system Φ₁).obj K) U n ⟶ H.obj (obj ((system Φ).obj K) U n) :=
    ((totalOnPostcompIso Φ hU H).inv.app K).f n
  have hi : I ≫ postcompHom Φ U H K n = 𝟙 _ :=
    (HomologicalComplex.comp_f _ _ n).symm.trans
      (congrArg (fun z => z.f n) (Iso.inv_hom_id_app (totalOnPostcompIso Φ hU H) K))
  let M : obj ((system (F ⋙ Φ')).obj K) U n ⟶ obj ((system Φ₁).obj K) U n :=
    mapObj U ((systemMap t).app K) n
  have hd : systemTransHom hU t K n = precompHom Φ' U F K n ≫ M ≫ I := rfl
  have key {X₁ X₂ X₃ X₄ X₅ : A'} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) (d : X₄ ⟶ X₃)
      (e : X₃ ⟶ X₅) (h : c ≫ d = 𝟙 _) : (a ≫ b ≫ c) ≫ d ≫ e = a ≫ b ≫ e := by
    simp only [assoc, reassoc_of% h]
  rw [hd]
  refine ((congrArg (_ ≫ ·) (postcompHom_proj Φ H K n s p).symm).trans
    (key _ M I _ _ hi)).trans ?_
  refine (congrArg (_ ≫ ·) (mapObj_proj ((systemMap t).app K) n s p)).trans ?_
  exact (assoc _ _ _).symm.trans (congrArg (· ≫ _) (precompHom_proj Φ' F K n s p))

include hU in
/-- Maps to the image of a degree are equal if they are on every term. -/
theorem map_proj_hom_ext {K : CochainComplex E ℤ} {n : ℤ} {Z : A'}
    {f g : Z ⟶ H.obj (obj ((system Φ).obj K) U n)}
    (h : ∀ s p, f ≫ H.map (proj ((system Φ).obj K) U n s p) =
      g ≫ H.map (proj ((system Φ).obj K) U n s p)) : f = g := by
  have hp : Mono (postcompHom Φ U H K n) :=
    inferInstanceAs (Mono (((totalOnPostcompIso Φ hU H).hom.app K).f n))
  rw [← cancel_mono (postcompHom Φ U H K n)]
  exact hom_ext fun s _ p _ => by simp only [assoc, postcompHom_proj]; exact h s p

omit [Φ.Additive] in
/-- A map of a degree is onto if it is on every term. -/
theorem epi_mapObj {G G' : Finset ι ⥤ CochainComplex A ℤ} (α : G ⟶ G') (n : ℤ)
    (h : ∀ s ∈ U, ∀ p, Epi ((α.app s).f p)) : Epi (mapObj U α n) where
  left_cancellation {Z} a b hab := by
    have key (s) (hs : s ∈ U) : incl G' U n s (n + 1 - (s.card : ℤ)) ≫ a =
        incl G' U n s (n + 1 - (s.card : ℤ)) ≫ b := by
      let q := n + 1 - (s.card : ℤ)
      have hi : incl G U n s q ≫ mapObj U α n = (α.app s).f q ≫ incl G' U n s q := by
        refine hom_ext fun t ht r hr => ?_
        rw [assoc, mapObj_proj, assoc]
        by_cases e : s = t ∧ q = r
        · obtain ⟨rfl, rfl⟩ := e
          rw [reassoc_of% (incl_proj (G := G) hs hr), incl_proj hs hr, comp_id]
        · rw [reassoc_of% (incl_proj_of_ne (G := G) n e), incl_proj_of_ne n e, zero_comp,
            comp_zero]
      have := h s hs q
      rw [← cancel_epi ((α.app s).f q), ← reassoc_of% hi, ← reassoc_of% hi, hab]
    rw [← id_comp a, ← id_comp b, ← sum_proj_incl G' U n, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun s hs => by rw [assoc, assoc, key s hs]

/-- A map of totalisations is onto if the map of systems is. -/
theorem epi_systemTrans (t : F ⋙ Φ' ⟶ Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)
    (h : ∀ (M : E) (s : Finset ι), s ∈ U → Epi ((t.app M).app s)) (K : CochainComplex E ℤ) :
    Epi ((systemTrans hU t).app K) := by
  have : Epi ((totalOnMap hU t).app K) := HomologicalComplex.epi_of_epi_f _ fun n =>
    epi_mapObj ((systemMap t).app K) n fun s hs p => h (K.X p) s hs
  rw [systemTrans, NatTrans.comp_app, NatTrans.comp_app]
  infer_instance

end CategoryTheory.AlternatingCech

namespace CategoryTheory.SquareZeroThickening

open AlternatingCech

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] {B' : Type u₂} [Category.{v₂} B'] [Abelian B']
  {C : Type u₃} [Category.{v₃} C] [Abelian C] {C' : Type u₄} [Category.{v₄} C'] [Abelian C']
  {𝔗 : SquareZeroThickening B B'} {𝔖 : SquareZeroThickening C C'}

/-- A finite sum of flat objects is flat. -/
theorem isFlat_of_sum_eq_id {X : C'} {κ : Type*} (s : Finset κ) (Y : κ → C')
    (p : ∀ k, X ⟶ Y k) (j : ∀ k, Y k ⟶ X) (h : ∑ k ∈ s, p k ≫ j k = 𝟙 X)
    (hY : ∀ k ∈ s, 𝔖.IsFlat (Y k)) : 𝔖.IsFlat X := fun A z hz => by
  rw [show 𝔖.unit.app X = 𝟙 X ≫ 𝔖.unit.app X from (id_comp _).symm, ← h,
    Preadditive.sum_comp, Functor.map_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hp : (z ≫ 𝔖.T'.map (p k)) ≫ 𝔖.ε.app (Y k) = 0 := by
    have := 𝔖.ε.naturality (p k)
    simp only [Functor.id_map] at this
    rw [assoc, this, reassoc_of% hz, zero_comp]
  have hu := 𝔖.unit.naturality (j k)
  simp only [Functor.id_map] at hu
  rw [assoc, hu, Functor.map_comp, Functor.map_comp]
  exact (assoc _ _ _).symm.trans ((assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hY k hk _ hp)).trans zero_comp))

variable {ι : Type w} [LinearOrder ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  (Ψ : B ⥤ Finset ι ⥤ C) [Ψ.Additive] (Ψ' : B' ⥤ Finset ι ⥤ C') [Ψ'.Additive]
  [∀ s, PreservesFiniteColimits (Ψ' ⋙ (evaluation (Finset ι) C').obj s)]
  (incl₀ : 𝔗.i ⋙ Ψ' ≅ Ψ ⋙ (Functor.whiskeringRight _ _ _).obj 𝔖.i)
  (twist₀' : 𝔗.T' ⋙ Ψ' ⟶ Ψ' ⋙ (Functor.whiskeringRight _ _ _).obj 𝔖.T')
  (hepi : ∀ (X : B') (s : Finset ι), s ∈ U → Epi ((twist₀'.app X).app s))
  (twist₀ : 𝔗.T ⋙ Ψ ⟶ Ψ ⋙ (Functor.whiskeringRight _ _ _).obj 𝔖.T)
  (hε : ∀ (X : B') (s : Finset ι), (twist₀'.app X).app s ≫ 𝔖.ε.app ((Ψ'.obj X).obj s) =
    (Ψ'.map (𝔗.ε.app X)).app s)
  (htwist : ∀ (N : B) (s : Finset ι), (Ψ'.map (𝔗.twistIso.hom.app N)).app s ≫
    (incl₀.hom.app (𝔗.T.obj N)).app s ≫ 𝔖.i.map ((twist₀.app N).app s) =
      (twist₀'.app (𝔗.i.obj N)).app s ≫ 𝔖.T'.map ((incl₀.hom.app N).app s) ≫
        𝔖.twistIso.hom.app ((Ψ.obj N).obj s))

include hU in
/-- The totalisation of a functor to systems, right exact at every set, is right exact. -/
theorem preservesFiniteColimits_totalOn : PreservesFiniteColimits (totalOn Ψ' hU) :=
  ⟨fun J _ _ => HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
    preservesColimitsOfShape_comp_totalOn_eval Ψ' hU n (𝟭 _) J fun _ _ _ => inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- **A lift of systems gives a lift of their totalisations.** -/
def systemLift : Lift (𝔗.mapComplexes (ComplexShape.up ℤ)) (𝔖.mapComplexes (ComplexShape.up ℤ)) :=
  have := preservesFiniteColimits_totalOn hU Ψ'
  { G := totalOn Ψ hU
    G' := totalOn Ψ' hU
    incl := totalOnPrecompIso Ψ' hU 𝔗.i ≪≫ totalOnIso hU incl₀ ≪≫
      (totalOnPostcompIso Ψ hU 𝔖.i).symm
    twist' := systemTrans hU twist₀'
    epi_twist' := epi_systemTrans hU twist₀' hepi
    twist := systemTrans hU twist₀
    map_ε := fun K => by
      ext n
      refine hom_ext fun s _ p _ => ?_
      change (systemTransHom hU twist₀' K n ≫ 𝔖.ε.app (obj ((system Ψ').obj K) U n)) ≫
          proj ((system Ψ').obj K) U n s p =
        mapObj U ((system Ψ').map ((𝔗.mapComplexes (ComplexShape.up ℤ)).ε.app K)) n ≫ _
      refine Eq.trans ?_ (mapObj_proj _ n s p).symm
      have := 𝔖.ε.naturality (proj ((system Ψ').obj K) U n s p)
      simp only [Functor.id_map] at this
      refine ((assoc _ _ _).trans (congrArg (_ ≫ ·) this.symm)).trans ?_
      refine ((assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (systemTransHom_proj hU twist₀' K n s p))).trans ?_
      exact (assoc _ _ _).trans (congrArg (_ ≫ ·) (hε (K.X p) s))
    twist_comp := fun K => by
      ext n
      let t := systemTransHom hU incl₀.hom
      change mapObj U ((system Ψ').map
          ((𝔗.mapComplexes (ComplexShape.up ℤ)).twistIso.hom.app K)) n ≫
          t ((𝔗.T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n ≫
            𝔖.i.map (systemTransHom hU twist₀ K n) =
        systemTransHom hU twist₀' ((𝔗.i.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n ≫
          𝔖.T'.map (t K n) ≫ 𝔖.twistIso.hom.app (obj ((system Ψ).obj K) U n)
      have key {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Z₁ Z₂ W₁ W₂ : C'} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {c : X₃ ⟶ X₄}
          {a' : X₁ ⟶ Z₁} {b' : Z₁ ⟶ Z₂} {c' : Z₂ ⟶ X₄} {q : X₄ ⟶ Y₃} {r : X₃ ⟶ Y₂} {c₀ : Y₂ ⟶ Y₃}
          {r' : X₂ ⟶ Y₁} {b₀ : Y₁ ⟶ Y₂} {p₀ : X₁ ⟶ W₁} {a₀ : W₁ ⟶ Y₁} {r'' : Z₂ ⟶ W₂}
          {c₀' : W₂ ⟶ Y₃} {a₀' : W₁ ⟶ W₂} (hc : c ≫ q = r ≫ c₀) (hb : b ≫ r = r' ≫ b₀)
          (ha : a ≫ r' = p₀ ≫ a₀) (hc' : c' ≫ q = r'' ≫ c₀') (ha' : a' ≫ b' ≫ r'' = p₀ ≫ a₀')
          (h : a₀ ≫ b₀ ≫ c₀ = a₀' ≫ c₀') : (a ≫ b ≫ c) ≫ q = (a' ≫ b' ≫ c') ≫ q := by
        simp only [assoc, hc, reassoc_of% hb, reassoc_of% ha, hc', reassoc_of% ha', h]
      refine map_proj_hom_ext hU (H := 𝔖.T ⋙ 𝔖.i) fun s p => ?_
      refine key (q := 𝔖.i.map (𝔖.T.map (proj ((system Ψ).obj K) U n s p)))
        (((𝔖.i.map_comp _ _).symm.trans (congrArg 𝔖.i.map
          (systemTransHom_proj hU twist₀ K n s p))).trans (𝔖.i.map_comp _ _))
        (systemTransHom_proj hU incl₀.hom ((𝔗.T.mapHomologicalComplex _).obj K) n s p)
        (mapObj_proj _ n s p)
        (𝔖.twistIso.hom.naturality (proj ((system Ψ).obj K) U n s p)).symm
        (((congrArg (_ ≫ ·) (((𝔖.T'.map_comp _ _).symm.trans (congrArg 𝔖.T'.map
          (systemTransHom_proj hU incl₀.hom K n s p))).trans (𝔖.T'.map_comp _ _))).trans
            (assoc _ _ _).symm).trans ((congrArg (· ≫ _)
              (systemTransHom_proj hU twist₀' ((𝔗.i.mapHomologicalComplex _).obj K) n s p)).trans
                (assoc _ _ _)))
        ((htwist (K.X p) s).trans (assoc _ _ _).symm) }

/-- A degree of the totalisation is flat if the values are. -/
theorem isFlat_systemLift {W : CochainComplex B' ℤ}
    (h : ∀ s ∈ U, ∀ p, 𝔖.IsFlat ((Ψ'.obj (W.X p)).obj s)) :
    (𝔖.mapComplexes (ComplexShape.up ℤ)).IsFlat
      ((systemLift hU Ψ Ψ' incl₀ twist₀' hepi twist₀ hε htwist).G'.obj W) :=
  𝔖.isFlat_mapComplexes _ fun n =>
    isFlat_of_sum_eq_id U (fun s => ((Ψ'.obj (W.X (n + 1 - (s.card : ℤ)))).obj s)) _ _
      (sum_proj_incl ((system Ψ').obj W) U n) fun s hs => h s hs _

end CategoryTheory.SquareZeroThickening

end
