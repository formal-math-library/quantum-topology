import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.ConeFamilies
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.RelativeColimitTransport

/-!
# Sifted colimits of bimodules

Let `p` be a coCartesian fibration whose fibres have the colimits of a sifted shape, and whose
transports preserve them.  Then every diagram of this shape of bimodules between two algebras over
an object of `Δᵐ` has a colimit relative to the projection, and its values at the objects over the
interval are colimits.

## Main results

* `Checks.MoritaMapping.exists_cone_proj`: cones whose values are colimits
* `Checks.MoritaMapping.exists_isInitialOver_proj`: relative colimits
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

open relativeCones relativeDiagrams

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {L : SSet.{u}}

/-- Every diagram of bimodules has a cone whose values are colimits. -/
theorem exists_cone_proj (hp : IsCoCartesianFibration p) (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _)
    (hT : ∀ c : Δ[1] ⟶ relativeCones p L, IsCoCartesianPath c →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hw : ∀ w : (relativeDiagrams p L) _⦋0⦌,
      ∃ z, (toDiagrams p L).app _ z = w ∧ IsColimitInFibre z)
    (hL : ∀ x : C _⦋0⦌, IsColimitInFibre ((constantCones p L).app _ x))
    (w : (relativeDiagrams (deltaBimodules.proj p A B) L) _⦋0⦌) :
    ∃ z, (toDiagrams (deltaBimodules.proj p A B) L).app _ z = w ∧
      ∀ ζ, IsColimitInFibre ((coneFamily (𝟙 _)).app _ (ζ, z)) := by
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let d : (Δ[0] : SSet.{u}) ⟶ relativeDiagrams (deltaBimodules.proj p A B) L :=
    SSet.yonedaEquiv.symm w
  have hinit : ∀ z : (relativeCones p L) _⦋0⦌, IsColimitInFibre z →
      IsInitialOver (toDiagrams p L) z := fun z hz =>
    isInitialOver_toDiagrams hp z fun a ha hpath => hT a hpath (ha ▸ hz)
  choose χ hχ hχc using fun b => hw ((diagramFamily d).app _ b)
  obtain ⟨f, hf⟩ := exists_hom_vertexSubcomplex χ
  let V := vertexSubcomplex (interval.{u} ⊗ Δ[0]) ⊓
    (InfinityCat.fullSubcomplex interval.{u} {ζ | ζ ∉ intervalEnds.{u}.obj _}).preimage (fst _ _)
  have hfd : f ≫ toDiagrams p L = (vertexSubcomplex _).ι ≫ diagramFamily d :=
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun y => by
      obtain ⟨v, rfl⟩ := exists_eq_map_const y
      refine (NatTrans.naturality_apply (f ≫ toDiagrams p L)
        (SimplexCategory.const k.unop ⦋0⦌ 0).op _).trans (Eq.trans ?_
          (NatTrans.naturality_apply ((vertexSubcomplex _).ι ≫ diagramFamily d) _ _).symm)
      refine congrArg ((relativeDiagrams p L).map _) ?_
      exact (congrArg ((toDiagrams p L).app _) (hf v)).trans (hχ v))
  obtain ⟨F, hF, hFp, hFv⟩ := exists_extension_of_isInitialOver hA hB d V
    (Subcomplex.homOfLE inf_le_left ≫ f) (by
      rw [Category.assoc, hfd]
      rfl) (fun v k x hx => by
      refine absurd ?_ (hx.2 (SimplexCategory.const ⦋0⦌ k.unop 0))
      exact intervalEnds.map _ (mem_intervalEnds_iff.2 ⟨v, x.1, rfl⟩))
    (fun b hb => ⟨mem_vertexSubcomplex b, (vertex_mem_fullSubcomplex_iff _).2 hb⟩)
    fun n b _ _ h => by
      exact hinit _ ((hf _).symm ▸ hχc _)
  have hFc : ∀ b, IsColimitInFibre (F.app _ b) := fun b => by
    by_cases hb : b.1 ∈ intervalEnds.{u}.obj _
    · obtain ⟨v, x, hx⟩ := mem_intervalEnds_iff.1 hb
      exact (congrArg IsColimitInFibre ((congrArg (fun y => F.app _ (y, b.2)) hx).symm.trans
        (congrArg (fun φ : NDelta.{u} 1 ⊗ Δ[0] ⟶ _ => φ.app _ (x, b.2)) (hFv v)))).mpr (hL _)
    · exact (congrArg IsColimitInFibre ((congrArg (fun φ : (V : SSet.{u}) ⟶ _ => φ.app _
        ⟨b, mem_vertexSubcomplex b, (vertex_mem_fullSubcomplex_iff _).2 hb⟩) hF).trans
          (hf b))).mpr (hχc b)
  obtain ⟨c, hc, hcd⟩ := exists_coneFamily_eq F d hFp hFv fun e t he => by
    let a : Δ[1] ⟶ interval.{u} ⊗ Δ[0] :=
      SSet.yonedaEquiv.symm ((e, (Δ[0] : SSet.{u}).σ 0 t) : (interval.{u} ⊗ Δ[0]) _⦋1⦌)
    have ha : SSet.yonedaEquiv a = (e, (Δ[0] : SSet.{u}).σ 0 t) := Equiv.apply_symm_apply _ _
    have h := isCoCartesianEdge_apex (G := {z | IsColimitInFibre z}) hp (fun _ h => h) hT (a ≫ F)
      (hFc _) (hFc _) fun l => by
      have h₁ := isCoCartesianEdge_family (diagram d) he (l, t)
      rw [Category.assoc, hFp, diagram_natural, diagram_diagramFamily]
      have hs : SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ L ◁ a ≫ leftSwap _ _ _) =
          (e, (L ⊗ Δ[0] : SSet.{u}).σ 0 (l, t)) :=
        Prod.ext (congrArg Prod.fst ha :) (Prod.ext
          (InfinityCat.const_app_one l (SSet.yonedaEquiv (𝟙 Δ[1]))) (congrArg Prod.snd ha :))
      exact (congrArg (IsCoCartesianEdge p) ((SSet.yonedaEquiv_comp _ (family (diagram d))).trans
        (congrArg ((family (diagram d)).app _) hs))).mpr h₁
    rw [apex, Category.assoc, SSet.yonedaEquiv_comp, ha] at h
    exact h
  refine ⟨c.app _ pt, ?_, fun ζ => ?_⟩
  · have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app _ pt) hcd
    refine h.trans ((congrArg (d.app _) ?_).trans (Equiv.apply_symm_apply SSet.yonedaEquiv w))
    exact SSet.stdSimplex.ext pt _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  · have h := hFc (ζ, pt)
    rw [← hc, ← Category.comp_id c, coneFamily_precomp] at h
    exact h

/-- A constant cone of sifted shape is a colimit cone in its fibre. -/
theorem isColimitInFibre_constantCones [InnerFibration p] (hL : IsSifted L) (x : C _⦋0⦌) :
    IsColimitInFibre ((constantCones p L).app _ x) := by
  intro s h y hh hy
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  have hc := cone_comp_constantCones (L := L) p (𝟙 C)
  have ha := apex_comp_constantCones (L := L) p (𝟙 C)
  rw [Category.id_comp] at hc ha
  have hy' : y.1 = x := hy.trans (congrArg (fun φ : C ⟶ C => φ.app _ x) ha)
  obtain rfl : h = SSet.const y := by
    rw [← cancel_mono (fibre p s).ι, hh, coneAt_app, hc, const_comp]
    ext d ⟨l, t⟩
    exact congrArg (C.map _) hy'.symm
  exact FoundationalLemmas.isColimitCocone_const_of_isSifted hL y

/-- **Sifted colimits of bimodules.**  If the fibres of `p` have the colimits of a sifted shape and
the transports preserve them, every diagram of bimodules of this shape over an object of `Δᵐ` has a
colimit relative to the projection, which is computed at the objects over the interval. -/
theorem exists_isInitialOver_proj (hp : IsCoCartesianFibration p) (hA : A ≫ p = 𝟙 _)
    (hB : B ≫ p = 𝟙 _) (hL : IsSifted L) (hcol : ∀ s, HasColimitsOfShape L (fibre p s : SSet.{u}))
    (hF : ∀ {s t : (NDelta.{u} (m + 1)) _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape L F)
    (w : (relativeDiagrams (deltaBimodules.proj p A B) L) _⦋0⦌) :
    ∃ z, (toDiagrams (deltaBimodules.proj p A B) L).app _ z = w ∧
      IsInitialOver (toDiagrams (deltaBimodules.proj p A B) L) z ∧
        ∀ ζ, IsColimitInFibre ((coneFamily (𝟙 _)).app _ (ζ, z)) := by
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  have := hp.1
  have hT := fun c hc h₀ => isColimitInFibre_of_isCoCartesianPath (L := L) hp hF c hc h₀
  obtain ⟨z, hz, hzc⟩ := exists_cone_proj hp hA hB hT (exists_isColimitInFibre hcol)
    (isColimitInFibre_constantCones hL) w
  exact ⟨z, hz, isInitialOver_toDiagrams_proj hA hB z fun ζ _ => isInitialOver_toDiagrams hp _
    fun a ha hpath => hT a hpath (ha ▸ hzc ζ), hzc⟩

end Checks.MoritaMapping

end
