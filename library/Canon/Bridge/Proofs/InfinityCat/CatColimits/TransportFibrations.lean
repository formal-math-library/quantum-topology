import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.MonomorphismLifting
import Canon.Bridge.Proofs.InfinityCat.CatColimits.CoconeFibrations
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPullback
import Canon.Lemmas.InfinityCat.CatColimits.TransportFamily

/-!
# Kan fibrations between spaces of maps that invert transport

The maps that invert a class of edges form a union of components of the core of the maps, hence a
Kan complex, and restriction along a monomorphism that keeps the classes is a Kan fibration.  So
the maps out of elements that invert transport form Kan complexes with Kan fibrations as
restrictions along monomorphisms of shapes.

## Main results

* `InfinityCat.kanComplex_invertingMaps`, `InfinityCat.fibration_invertingRestrict`.
* `InfinityCat.isGluedOnSimplices_transportFamily`,
  `InfinityCat.isIsofibration_transportFamily_boundary`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat

variable {A A' T : SSet.{w}} {S : A _⦋1⦌ → Prop} {S' : A' _⦋1⦌ → Prop} [Quasicategory T]

/-- Along a map from a simplex into the core two vertices invert a class together. -/
theorem vertex_mem_invertingVertices_iff {n : ℕ} (l : Δ[n] ⟶ (ihom A).obj T)
    (hl : Subcomplex.range l ≤ core ((ihom A).obj T)) {a b : Fin (n + 1)} (h : a ≤ b) :
    l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) ∈ invertingVertices S T ↔
      l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b) ∈ invertingVertices S T := by
  let e : (Δ[n] : SSet.{w}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b h)
  have he : l.app (op ⦋1⦌) e ∈ (core ((ihom A).obj T)).obj _ := hl _ ⟨_, rfl⟩
  have key := mem_invertingVertices_iff_of_edge (S := S) he
  rw [← δ_naturality_apply, ← δ_naturality_apply] at key
  have e₁ : (Δ[n] : SSet.{w}).δ 1 e = stdSimplex.obj₀Equiv.symm a :=
    stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)
  have e₀ : (Δ[n] : SSet.{w}).δ 0 e = stdSimplex.obj₀Equiv.symm b :=
    stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)
  rwa [e₁, e₀] at key

/-- A map from a simplex into the core lies in the maps that invert a class as soon as one of its
vertices does. -/
theorem range_le_invertingMaps {n : ℕ} (l : Δ[n] ⟶ (ihom A).obj T)
    (hl : Subcomplex.range l ≤ core ((ihom A).obj T)) (a : Fin (n + 1))
    (ha : l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) ∈ invertingVertices S T) :
    Subcomplex.range l ≤ invertingMaps S T := by
  refine le_inf hl (range_le_fullSubcomplex l fun y => ?_)
  obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  rcases le_total a b with h | h
  · exact (vertex_mem_invertingVertices_iff l hl h).1 ha
  · exact (vertex_mem_invertingVertices_iff l hl h).2 ha

/-- The apex vertex of a horn lies in it. -/
theorem obj₀Equiv_symm_mem_horn {n : ℕ} (k : Fin (n + 2)) :
    stdSimplex.obj₀Equiv.symm k ∈
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{w}).Subcomplex).obj (op ⦋0⦌) := by
  refine (mem_horn_iff_notMem_range _ k).2 ?_
  obtain ⟨j, hj⟩ := exists_ne k
  exact ⟨j, hj, fun ⟨_, hr⟩ => hj hr.symm⟩

/-- Restriction along a monomorphism that keeps the classes is a Kan fibration. -/
theorem fibration_invertingRestrict (i : A' ⟶ A) [Mono i] (hi : ∀ c, S' c → S (i.app _ c)) :
    Fibration (invertingRestrict (S := S) (S' := S') (T := T) i hi) := by
  rw [fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {u v} sq => ?_⟩
  have hcore : ∀ {B : SSet.{w}}, core ((ihom B).obj T) = SSet.core ((ihom B).obj T) :=
    fun {B} => core_eq_core ((ihom B).obj T)
  have := HigherCat.Bridge.fibration_coreMap_pre (X := T) i
  let u' : (Λ[n + 1, k] : SSet.{w}) ⟶ (SSet.core ((ihom A).obj T) : SSet.{w}) :=
    Subcomplex.lift (u ≫ (invertingMaps S T).ι) (by
      rintro d _ ⟨z, rfl⟩
      exact hcore (B := A) ▸ (u.app d z).2.1)
  let v' : (Δ[n + 1] : SSet.{w}) ⟶ (SSet.core ((ihom A').obj T) : SSet.{w}) :=
    Subcomplex.lift (v ≫ (invertingMaps S' T).ι) (by
      rintro d _ ⟨z, rfl⟩
      exact hcore (B := A') ▸ (v.app d z).2.1)
  have sq' : CommSq u' Λ[n + 1, k].ι (SSet.coreMap ((MonoidalClosed.pre i).app T)) v' :=
    ⟨(cancel_mono (SSet.core ((ihom A').obj T)).ι).1
      (congrArg (· ≫ (invertingMaps S' T).ι) sq.w :)⟩
  let l := sq'.lift ≫ (SSet.core ((ihom A).obj T)).ι
  have hl : Subcomplex.range l ≤ core ((ihom A).obj T) := by
    rintro d _ ⟨z, rfl⟩
    exact hcore.symm ▸ (sq'.lift.app d z).2
  have hl₀ : Λ[n + 1, k].ι ≫ l = u ≫ (invertingMaps S T).ι :=
    (congrArg (· ≫ (SSet.core ((ihom A).obj T)).ι) sq'.fac_left :)
  have ha : l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) ∈ invertingVertices S T := by
    have hk := obj₀Equiv_symm_mem_horn.{w} k
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ (op ⦋0⦌)) ⟨_, hk⟩
    exact h.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 (u.app (op ⦋0⦌) ⟨_, hk⟩).2.2
  refine ⟨⟨⟨Subcomplex.lift l (range_le_invertingMaps l hl k ha), ?_, ?_⟩⟩⟩
  · exact (cancel_mono (invertingMaps S T).ι).1 hl₀
  · exact (cancel_mono (invertingMaps S' T).ι).1
      (congrArg (· ≫ (SSet.core ((ihom A').obj T)).ι) sq'.fac_right :)

/-- The maps that invert a class of edges form a Kan complex. -/
theorem kanComplex_invertingMaps : KanComplex (invertingMaps S T : SSet.{w}) := by
  refine ⟨((fibration_iff _).2 ?_).mem⟩
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {u v} sq => ?_⟩
  have := kanComplex_core ((ihom A).obj T)
  obtain ⟨l, hl⟩ := KanComplex.hornFilling
    (u ≫ Subcomplex.homOfLE (inf_le_left : invertingMaps S T ≤ core _))
  have ha : (l ≫ (core _).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) ∈ invertingVertices S T := by
    have hk := obj₀Equiv_symm_mem_horn.{w} k
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) ⟨_, hk⟩
    exact cast (congrArg (· ∈ invertingVertices S T) (congrArg Subtype.val h :))
      ((vertex_mem_fullSubcomplex_iff _).1 (u.app (op ⦋0⦌) ⟨_, hk⟩).2.2)
  exact ⟨⟨⟨Subcomplex.lift (l ≫ (core _).ι) (range_le_invertingMaps _ (fun _ _ ⟨z, hz⟩ =>
      hz ▸ (l.app _ z).2) k ha),
    (cancel_mono (invertingMaps S T).ι).1 ((congrArg (· ≫ (core _).ι) hl.symm :)),
    terminal.hom_ext _ _⟩⟩⟩

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) (T : CatObj.{w})

/-- The maps out of elements that invert transport, read in the universe of cocones, are glued on
simplices. -/
theorem isGluedOnSimplices_transportFamily :
    CatLimits.IsGluedOnSimplices (transportFamily p T ⋙ SSet.uliftFunctor.{w + 1, w}) :=
  IsSheafOnSimplicesOver.coyoneda_of_levels
    (IsSheafOnSimplicesOver.uliftFunctor_levels (isSheafOnSimplicesOver_transportFamily p T))

/-- The maps out of elements that invert transport form Kan complexes. -/
theorem kanComplex_transportFamily (C : (Over K)ᵒᵖ) :
    KanComplex ((transportFamily p T ⋙ SSet.uliftFunctor.{w + 1, w}).obj C) :=
  (SSet.Ulift.kanComplex_iff.{w + 1} _).2 kanComplex_invertingMaps

/-- The elements over a monomorphism of shapes map injectively. -/
theorem mono_elementsRebase {C D : Over K} (g : C ⟶ D) [Mono g.left] :
    Mono (elementsRebase CatObj.forget p g.left (Over.w g)) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun m => (mono_iff_injective _).2 fun a b h => ?_
  refine elementsPull_ext CatObj.forget p _
    ((mono_iff_injective (g.left.app m)).1 inferInstance (congrArg Sigma.fst h)) ?_
  rw [← elementsPull_elementsRebase CatObj.forget p g.left (Over.w g),
    ← elementsPull_elementsRebase CatObj.forget p g.left (Over.w g)]
  exact congrArg _ h

/-- Restriction of maps out of elements to the boundary of a simplex is an isofibration. -/
theorem isIsofibration_transportFamily_boundary (n : ℕ) (s : (Δ[n] : SSet.{w}) ⟶ K) :
    IsIsofibration ((transportFamily p T ⋙ SSet.uliftFunctor.{w + 1, w}).map
      (CatLimits.boundaryOver s).op) := by
  have := kanComplex_transportFamily p T
  have : Mono (CatLimits.boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
  have := mono_elementsRebase p (CatLimits.boundaryOver s)
  have : Fibration (transportRestrict p T (CatLimits.boundaryOver s)) :=
    fibration_invertingRestrict _ _
  have : Fibration ((transportFamily p T ⋙ SSet.uliftFunctor.{w + 1, w}).map
      (CatLimits.boundaryOver s).op) :=
    SSet.Ulift.fibration_map (transportRestrict p T (CatLimits.boundaryOver s))
  exact isIsofibration_of_fibration _

end InfinityCat
