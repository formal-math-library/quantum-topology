import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types

/-!
# Sequential colimits of homotopy pullbacks

A sequential colimit of homotopy pullback squares of simplicial sets is a homotopy pullback square.

## Main results

* `AdditionalLemmas.PBordSegal.fibration_of_isColimit`: sequential colimits of Kan fibrations.
* `AdditionalLemmas.PBordSegal.isHomotopyPullback_of_isColimit`: sequential colimits of homotopy
  pullbacks.
-/

universe u

open CategoryTheory Simplicial Limits Opposite HomotopicalAlgebra HigherCat Published2.SharpMap
  CobordismProgram
open scoped SSet.modelCategoryQuillen

namespace AdditionalLemmas.PBordSegal

variable {F G : ℕ ⥤ SSet.{u}} {p : F ⟶ G} {c : Cocone F} (hc : IsColimit c) {d : Cocone G}
  (hd : IsColimit d) {m : c.pt ⟶ d.pt} (hm : ∀ n, c.ι.app n ≫ m = p.app n ≫ d.ι.app n)

include hc hd hm

/-- The right lifting property against a map of finite simplicial sets passes to sequential
colimits. -/
theorem hasLiftingProperty_of_isColimit {A B : SSet.{u}} [A.Finite] [B.Finite] (i : A ⟶ B)
    (hp : ∀ n, HasLiftingProperty i (p.app n)) : HasLiftingProperty i m := by
  refine ⟨fun {top bottom} sq => ?_⟩
  have (X : SSet.{u}) [X.Finite] :
      PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)) :=
    preservesFilteredColimitsOfSize_shrink _
  obtain ⟨n, (a : A ⟶ F.obj n), (ha : a ≫ c.ι.app n = top)⟩ :=
    Types.jointly_surjective_of_isColimit (isColimitOfPreserves (coyoneda.obj (op A)) hc) top
  obtain ⟨n', (b : B ⟶ G.obj n'), (hb : b ≫ d.ι.app n' = bottom)⟩ :=
    Types.jointly_surjective_of_isColimit (isColimitOfPreserves (coyoneda.obj (op B)) hd) bottom
  have h : (a ≫ p.app n) ≫ d.ι.app n = (i ≫ b) ≫ d.ι.app n' := by
    rw [Category.assoc, ← hm n, reassoc_of% ha, sq.w, Category.assoc, hb]
  obtain ⟨r, u, v, (e : (a ≫ p.app n) ≫ G.map u = (i ≫ b) ≫ G.map v)⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _
      (isColimitOfPreserves (coyoneda.obj (op A)) hd)).1 h
  have sq' : CommSq (a ≫ F.map u) i (p.app r) (b ≫ G.map v) :=
    ⟨by rw [Category.assoc, p.naturality, ← Category.assoc, e, Category.assoc]⟩
  have := hp r
  exact ⟨⟨{
    l := sq'.lift ≫ c.ι.app r
    fac_left := by rw [← Category.assoc, sq'.fac_left, Category.assoc, c.w, ha]
    fac_right := by
      rw [Category.assoc, hm, ← Category.assoc, sq'.fac_right, Category.assoc, d.w, hb] }⟩⟩

/-- A sequential colimit of Kan fibrations is a Kan fibration. -/
theorem fibration_of_isColimit (hp : ∀ n, Fibration (p.app n)) : Fibration m := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  exact hasLiftingProperty_of_isColimit hc hd hm _ fun k =>
    (SSet.modelCategoryQuillen.fibration_iff _).1 (hp k) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) j)

omit hm in
/-- The maps of colimits that natural squares of sequences give form squares. -/
theorem comp_desc_precompose {F' G' : ℕ ⥤ SSet.{u}} {α : F ⟶ F'} {β : G ⟶ G'} {q : F' ⟶ G'}
    (e : p ≫ β = α ≫ q) (hm : ∀ n, c.ι.app n ≫ m = p.app n ≫ d.ι.app n) :
    m ≫ hd.desc ((Cocone.precompose β).obj (colimit.cocone G')) =
      hc.desc ((Cocone.precompose α).obj (colimit.cocone F')) ≫ colim.map q :=
  hc.hom_ext fun n => by
    rw [reassoc_of% (hm n), hd.fac, ← Category.assoc (c.ι.app n), hc.fac]
    have := NatTrans.congr_app e n
    simp only [NatTrans.comp_app] at this
    simp [reassoc_of% this]

omit hc hd hm

/-- **A sequential colimit of homotopy pullback squares is a homotopy pullback square.** -/
theorem isHomotopyPullback_of_isColimit {W X Y Z : ℕ ⥤ SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : ∀ n, IsHomotopyPullback (a.app n) (b.app n) (f.app n) (g.app n)) {cW : Cocone W}
    (hW : IsColimit cW) {cX : Cocone X} (hX : IsColimit cX) {cY : Cocone Y} (hY : IsColimit cY)
    {cZ : Cocone Z} (hZ : IsColimit cZ) {a' : cW.pt ⟶ cX.pt} {b' : cW.pt ⟶ cY.pt}
    {f' : cX.pt ⟶ cZ.pt} {g' : cY.pt ⟶ cZ.pt}
    (ha : ∀ n, cW.ι.app n ≫ a' = a.app n ≫ cX.ι.app n)
    (hb : ∀ n, cW.ι.app n ≫ b' = b.app n ≫ cY.ι.app n)
    (hf : ∀ n, cX.ι.app n ≫ f' = f.app n ≫ cZ.ι.app n)
    (hg : ∀ n, cY.ι.app n ≫ g' = g.app n ≫ cZ.ι.app n) : IsHomotopyPullback a' b' f' g' := by
  obtain ⟨C, j, p, fac, -, hj, hp⟩ := exists_factorization_sequence g
  have hj' := fun n => IsWeakEquivalence.of_anodyneExtensions (hj n)
  have hsharp : ∀ {X Y : SSet.{u}} (p : X ⟶ Y), Fibration p → IsSharp p := fun p _ =>
    isSharp_of_vertex fun _ _ _ _ _ _ _ _ _ => isWeakEquivalence_vertex_of_fibration
  -- the strict pullback of the fibrations
  have sq := IsPullback.of_hasPullback f p
  have w : a ≫ f = (b ≫ j) ≫ p := by
    rw [Category.assoc, fac]
    exact NatTrans.ext (funext fun n => (h n).w)
  let ω : W ⟶ pullback f p := pullback.lift a (b ≫ j) w
  have hω₁ : a ≫ 𝟙 X = ω ≫ pullback.fst f p := by rw [pullback.lift_fst, Category.comp_id]
  have hω₂ : b ≫ j = ω ≫ pullback.snd f p := (pullback.lift_snd _ _ _).symm
  have hf₁ : f ≫ 𝟙 Z = 𝟙 X ≫ f := by simp
  have hg₁ : g ≫ 𝟙 Z = j ≫ p := by rw [fac, Category.comp_id]
  have hω : ∀ n, IsWeakEquivalence (ω.app n) := fun n =>
    (h n).isWeakEquivalence_of_map (isHomotopyPullback_of_isSharp (hsharp _ (hp n)) (sq.app n))
      (isWeakEquivalence_id _) (hj' n) (isWeakEquivalence_id _) (NatTrans.congr_app hω₁ n)
      (NatTrans.congr_app hω₂ n) (NatTrans.congr_app hf₁ n) (NatTrans.congr_app hg₁ n)
  have hcol := isHomotopyPullback_of_isSharp (hsharp _ (fibration_of_isColimit
    (colimit.isColimit C) (colimit.isColimit Z) (m := colim.map p) (by simp) hp)) (sq.map colim)
  have hw' : a' ≫ f' = b' ≫ g' := hW.hom_ext fun n => by
    rw [reassoc_of% (ha n), hf n, reassoc_of% (hb n), hg n, reassoc_of% (h n).w]
  exact (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_of_isColimit ω hω hW (colimit.isColimit _) _ (hW.fac _))
    (isWeakEquivalence_of_isColimit (𝟙 X) (fun _ => isWeakEquivalence_id _) hX (colimit.isColimit _)
      _ (hX.fac _))
    (isWeakEquivalence_of_isColimit j hj' hY (colimit.isColimit _) _ (hY.fac _))
    (isWeakEquivalence_of_isColimit (𝟙 Z) (fun _ => isWeakEquivalence_id _) hZ (colimit.isColimit _)
      _ (hZ.fac _)) (comp_desc_precompose hW hX hω₁ ha) (comp_desc_precompose hW hY hω₂ hb)
    (comp_desc_precompose hX hZ hf₁ hf) (comp_desc_precompose hY hZ hg₁ hg) hw' hcol.w).2 hcol

end AdditionalLemmas.PBordSegal
