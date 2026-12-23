import Canon.Lemmas.ComplementaryLemmas.Crystal.Overlaps
import Canon.Lemmas.ComplementaryLemmas.Crystal.Refinement
import Canon.Lemmas.ComplementaryLemmas.LineStack.Effective

/-!
# Étale descent of invertible modules on the crystalline site
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme Pseudofunctor Bicategory

namespace ComplementaryLemmas

namespace LineStack

variable {C : Type*} [Category C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {J : GrothendieckTopology C}
  [F.IsPrestack J]

/-- A descent datum is effective if its restriction to a refinement is. -/
theorem nonempty_iso_of_pullFunctor {ι ι' : Type*} {T : C} {Y : ι → C} {f : ∀ i, Y i ⟶ T}
    {Z : ι' → C} {f' : ∀ j, Z j ⟶ T} {α : ι' → ι} {p : ∀ j, Z j ⟶ Y (α j)}
    (w : ∀ j, p j ≫ f (α j) = f' j) (hf' : Sieve.ofArrows _ f' ∈ J T) {D : F.DescentData f}
    {x : F.obj ⟨op T⟩} (e : (F.toDescentData f').obj x ≅ (DescentData.pullFunctor F (p := 𝟙 T)
      (fun j => (w j).trans (Category.comp_id _).symm)).obj D) :
    Nonempty ((F.toDescentData f).obj x ≅ D) :=
  ⟨(DescentData.fullyFaithfulPullFunctor F w hf').preimageIso
    ((DescentData.toDescentDataCompPullFunctorIso F _).app x ≪≫
      (F.toDescentData f').mapIso ((Cat.Hom.toNatIso (F.mapId _)).app x) ≪≫ e)⟩

end LineStack

namespace Crystal

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k}
  {F : LocallyDiscrete (X.Crystalline π)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (L : LineStack F (crystallineStructurePresheaf X π))

include L

theorem isPrestack : F.IsPrestack (crystallineTopology X π) :=
  IsPrestack.of_precoverage (J := covering X π) fun T R hR => by
    obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
    exact (isPrestackFor_ofArrows_iff F f).2
      (L.nonempty_fullyFaithful (isSheaf_structurePresheaf.isSheafFor_of_mem_precoverage hR))

theorem isStack : F.IsStack (crystallineTopology X π) :=
  IsStack.of_precoverage (J := covering X π) fun T R hR => by
    obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
    have := isPrestack L
    obtain ⟨hff⟩ :=
      L.nonempty_fullyFaithful (isSheaf_structurePresheaf.isSheafFor_of_mem_precoverage hR)
    have := hff.full
    have := hff.faithful
    have : (F.toDescentData f).EssSurj := ⟨fun D => by
      choose l n hln using
        fun i (q : PrimeSpectrum (functions (Y i))) => L.exists_notMem (D.obj i) q
      obtain ⟨ι', _, Z, α, q, p, hZ, hu⟩ := exists_refinement hR (fun i q => l i q (n i q)) hln
      obtain ⟨hs, he, -⟩ := mem_covering_iff.1 hZ
      let (j : ι') := algebra (p j ≫ f (α j))
      have (j : ι') : Module.Flat (functions T) (functions (Z j)) :=
        (RingHom.Etale.iff_flat_and_formallyUnramified.1 (he j)).1
      let D' := (DescentData.pullFunctor F (p := 𝟙 T) (p' := p) (f' := fun j => p j ≫ f (α j))
        (fun j => (Category.comp_id _).symm)).obj D
      let e (j : ι') : L.S (D'.obj j) := L.res (p j) (D.obj (α j)) (n (α j) (q j))
      have he' (j : ι') : L.IsGenerator (e j) := .of_isUnit (hu j)
      obtain ⟨x, ⟨e⟩⟩ := LineStack.exists_iso_of_isGenerator he' (overlaps fun j => p j ≫ f (α j))
        (fun _ _ => rfl) (isSheaf_structurePresheaf.isSheafFor_of_mem_precoverage hZ) fun I hI => by
          by_contra h
          obtain ⟨m, hm, hle⟩ := I.exists_le_maximal h
          obtain ⟨j, q, hq⟩ := hs ⟨m, hm.isPrime⟩
          refine q.isPrime.ne_top (top_le_iff.1 ((hI j).ge.trans (Ideal.map_le_iff_le_comap.2 ?_)))
          exact hle.trans (congrArg PrimeSpectrum.asIdeal hq).ge
      exact ⟨x, LineStack.nonempty_iso_of_pullFunctor (J := crystallineTopology X π) (fun j => rfl)
        (Precoverage.generate_mem_toGrothendieck hZ) e⟩⟩
    exact (isStackFor_ofArrows_iff F f).2 { }

end Crystal

end ComplementaryLemmas
