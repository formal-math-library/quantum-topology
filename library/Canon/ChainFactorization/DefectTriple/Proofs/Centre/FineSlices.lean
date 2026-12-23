/-
The fine factorisations of an arrow of single cubes are cofinal.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.ArrowSlices
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.LittleSingles
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.FineDescent
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.FineIndex
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.ArrowLabels

/-!
# Fine factorisations of an arrow of single cubes

In positive dimension the factorisations of an arrow of families of single cubes whose first
leg is fine are cofinal in the slice over its target: descent along fine arrows of little cubes,
carried along the change of universe and the isomorphism with families of single cubes.

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.

## Main results

* `FieldTheoryResults.DefectTriple.isCofinal_fineSlice`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite InfinityCat FactorizationHomology SSet.coneSlice
open SSet.overVertex (fullSlice)
open InfinityCat.LeftLocalization (slice sliceEnd altSliceOfSlice sliceEdge)

universe u

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An arrow of pointed sets is injective off the base point. -/
abbrev IsFineIndex (e : ComposableArrows FinPtd.{u} 1) : Prop :=
  ∀ i j : Fin (e.obj 0).card, ComposableArrows.hom e i = ComposableArrows.hom e j →
    ComposableArrows.hom e i ≠ none → i = j

/-- An isomorphism is cofinal. -/
theorem isCofinal_of_isIso_map {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] : SSet.IsCofinal f :=
  SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso f)

variable {d : ℕ} {y : (SimplicialNerve (CubeFam d)) _⦋0⦌}

/-- The index of a slice over a vertex of little cubes. -/
abbrev littleIndex (y : (SimplicialNerve (CubeFam d)) _⦋0⦌) :
    (fullSlice y (fun _ => True) : SSet.{0}) ⟶ NFin.{0} :=
  (fullSlice y fun _ => True).ι ≫ SSet.overVertex.forget y ≫ LittleCubesOperad.proj d

/-- Fine arrows out of a vertex are cofinal in a slice of little cubes. -/
theorem isCofinal_littleFine (hd : 0 < d)
    (s : (fullSlice y (fun _ => True) : SSet.{0}) _⦋0⦌) :
    SSet.IsCofinal (((altSlice (SSet.const s : (Δ[0] : SSet.{0}) ⟶
        (fullSlice y (fun _ => True) : SSet.{0}))).fullSubcomplex_o
          fun c => legClass (littleIndex y) IsFineIndex c).ι ≫ altSlice.forget _) := by
  let F : SSet.{0} := (fullSlice y (fun _ => True) : SSet.{0})
  let π := toPart (fullSlice y (fun _ => True)) le_rfl
  let B := SSet.arrowClass (π.app _ s) (IsFineArrow (d := d))
  let A := sourceArrows (SSet.Subcomplex.ofSimplex s) B
  have h₀ : (SSet.Subcomplex.ofSimplex s).ι = SSet.const s :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => by
      obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
      refine hg.symm.trans ?_
      rw [Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) g (SimplexCategory.const _ _ 0)]
      rfl
  have hA : A.ι ≫ arrowSource F = SSet.const s := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) ⟨_, x.2.1⟩
  let j : (A : SSet.{0}) ⟶ slice s := pullback.lift
    (SSet.stdSimplex.isTerminalObj₀.from _) A.ι (by rw [hA, SSet.comp_const])
  have := InfinityCat.LeftLocalization.isIso_altSliceOfSlice s
  -- the classes agree
  have hfine : ∀ z : (slice s) _⦋0⦌,
      legClass (littleIndex y) IsFineIndex ((altSliceOfSlice s).app _ z) ↔
        IsFineArrow (((ihom (Δ[1] : SSet.{0})).map π).app _
          ((pullback.snd _ _ : slice s ⟶ _).app _ z)) := fun z => by
    refine Iff.trans ?_ (isFineArrow_iff _).symm
    let w := (pullback.snd _ _ : slice s ⟶ _).app _ z
    refine iff_of_eq (congrArg IsFineIndex ?_)
    show (LittleCubesOperad.proj d).app _ _ = _
    refine congrArg ((LittleCubesOperad.proj d).app (op ⦋1⦌)) ?_
    rw [InfinityCat.LeftLocalization.altSliceOfSlice_app]
    show (SSet.overVertex.forget y).app _ ((fullSlice y fun _ => True).ι.app _
      (altSlice.legEdge (altSlice.edgeVertex s (sliceEdge z)) _)) = _
    have e₁ : altSlice.legEdge (altSlice.edgeVertex s (sliceEdge z))
        (SSet.stdSimplex.obj₀Equiv.symm 0) = (sliceEdge z).edge := by
      rw [altSlice.edgeVertex, altSlice.legEdge_coconeVertexOf]
      exact SSet.yonedaEquiv_symm_app_objEquiv_symm (sliceEdge z).edge (𝟙 _) |>.trans
        (Functor.map_id_apply _ _ _)
    rw [e₁, SSet.sectionVertexMap_map]
    refine congrArg (fun e => (SSet.overVertex.forget y).app _
      ((fullSlice y fun _ => True).ι.app _ e)) ?_
    let E : (Δ[1] : SSet.{0}) ⊗ (ihom (Δ[1] : SSet.{0})).obj F ⟶ F := (ihom.ev _).app F
    let a : (Δ[1] : SSet.{0}) _⦋1⦌ := InfinityCat.LeftLocalization.arrow
    have h₁ : (sliceEdge z).edge = E.app _ ((a,
        (pullback.snd _ _ : slice s ⟶ _).app _ ((slice s).σ 0 z)) :
          ((Δ[1] : SSet.{0}) ⊗ (ihom (Δ[1] : SSet.{0})).obj F).obj (op ⦋1⦌)) := by
      show (uncurry (pullback.snd _ _ : slice s ⟶ _)).app _ _ = _
      rw [uncurry_eq]
      rfl
    have h₂ : (SSet.sectionVertexMap w).app _ a = E.app _ ((a,
        ((ihom (Δ[1] : SSet.{0})).obj F).σ 0 w) :
          ((Δ[1] : SSet.{0}) ⊗ (ihom (Δ[1] : SSet.{0})).obj F).obj (op ⦋1⦌)) := by
      show (uncurry (SSet.yonedaEquiv.symm w)).app _ _ = _
      rw [uncurry_eq]
      show E.app _ ((_, (SSet.yonedaEquiv.symm w).app _ _) :
          ((Δ[1] : SSet.{0}) ⊗ (ihom (Δ[1] : SSet.{0})).obj F).obj (op ⦋1⦌)) = _
      rw [SSet.yonedaEquiv_symm_zero]
      refine congrArg (E.app _) (Prod.ext rfl ?_)
      exact congrArg (fun θ => ((ihom (Δ[1] : SSet.{0})).obj F).map (Quiver.Hom.op θ) w)
        (Subsingleton.elim _ _)
    rw [h₁, SSet.σ_naturality_apply]
    exact h₂.symm
  let sn : slice s ⟶ (ihom (Δ[1] : SSet.{0})).obj F := pullback.snd _ _
  have hmem : ∀ {m} (z : (slice s).obj m),
      sn.app m z ∈ A.obj m ↔
        (altSliceOfSlice s).app m z ∈ ((altSlice (SSet.const s : (Δ[0] : SSet.{0}) ⟶ F))
          |>.fullSubcomplex_o fun c => legClass (littleIndex y) IsFineIndex c).obj m :=
    fun {m} z => by
      have hsrc : (Canon.evalVertex (SSet.intervalVertex 0) F).app m (sn.app m z) =
          F.map (SimplexCategory.const m.unop ⦋0⦌ 0).op s :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition : pullback.fst (SSet.const s) (arrowSource F) ≫ SSet.const s = _) m)
            z).symm
      have hvert : ∀ i : Fin (m.unop.len + 1),
          ((ihom (Δ[1] : SSet.{0})).obj
            ((SimplicialNerve (CubeFam d)).fullSubcomplex_o fun _ => True : SSet.{0})).map
              (SimplexCategory.const ⦋0⦌ m.unop i).op (((ihom _).map π).app m (sn.app m z)) =
            ((ihom _).map π).app _ (sn.app _ ((slice s).map
              (SimplexCategory.const ⦋0⦌ m.unop i).op z)) := fun i => by
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      refine ⟨fun h i => ?_, fun h => ⟨?_, ?_, fun i => ?_⟩⟩
      · rw [← NatTrans.naturality_apply]
        exact (hfine _).2 (hvert i ▸ h.2.2 i)
      · show _ ∈ (SSet.Subcomplex.ofSimplex s).obj m
        exact Set.mem_of_eq_of_mem hsrc
          ((SSet.Subcomplex.ofSimplex s).map _ (SSet.Subcomplex.mem_ofSimplex_obj s))
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          (Canon.ihom_map_evalVertex π (SSet.intervalVertex 0)) m) _).trans ?_
        exact (congrArg (π.app m) hsrc).trans (NatTrans.naturality_apply π _ s)
      · show IsFineArrow _
        rw [hvert i]
        refine (hfine _).1 ?_
        rw [NatTrans.naturality_apply]
        exact h i
  let K := (altSlice (SSet.const s : (Δ[0] : SSet.{0}) ⟶ F)).fullSubcomplex_o
    fun c => legClass (littleIndex y) IsFineIndex c
  have hj : j ≫ sn = A.ι := pullback.lift_snd _ _ _
  let k : (A : SSet.{0}) ⟶ (K : SSet.{0}) := SSet.Subcomplex.lift (j ≫ altSliceOfSlice s) (by
    rintro m - ⟨x, rfl⟩
    exact (hmem (j.app m x)).1
      (Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hj m) x) x.2))
  have : Mono (SSet.const s : (Δ[0] : SSet.{0}) ⟶ F) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  have : Mono sn := inferInstanceAs (Mono (pullback.snd _ _))
  have hinj : ∀ m, Function.Injective (sn.app m) := fun m =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance m)
  have : ∀ m, IsIso (k.app m) := fun m => by
    have hα := (isIso_iff_bijective ((altSliceOfSlice s).app m)).1 inferInstance
    refine (isIso_iff_bijective _).2 ⟨fun x x' h => Subtype.ext ?_, fun w => ?_⟩
    · have h' : j.app m x = j.app m x' := hα.1 (congrArg Subtype.val h)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj m) x).symm.trans
        ((congrArg (sn.app m) h').trans (ConcreteCategory.congr_hom (NatTrans.congr_app hj m) x'))
    · obtain ⟨z, hz⟩ := hα.2 w.1
      refine ⟨⟨sn.app m z, (hmem z).2 (Set.mem_of_eq_of_mem hz w.2)⟩, Subtype.ext ?_⟩
      refine Eq.trans (congrArg ((altSliceOfSlice s).app m) ?_) hz
      exact hinj m (ConcreteCategory.congr_hom (NatTrans.congr_app hj m) _)
  have : IsIso k := NatIso.isIso_of_isIso_app _
  refine (isCofinal_of_isIso_map k).of_comp ?_
  have e : k ≫ K.ι ≫ altSlice.forget _ = arrowsTarget (SSet.Subcomplex.ofSimplex s) B := by
    refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ?_
    rw [Category.assoc]
    refine (congrArg (j ≫ ·) (altSlice.lift_forget' _ _ _ _)).trans ?_
    show j ≫ sn ≫ arrowTarget F = _
    rw [reassoc_of% hj]
    rfl
  rw [e]
  exact isCofinal_fineDescent hd (fun _ => trivial) s

section Transport

/-- A cofinal part in a larger universe, carried along isomorphisms. -/
theorem isCofinal_fullPart_ulift {A B : SSet.{0}} {A' B' : SSet.{u}}
    (Ψ : SSet.uliftFunctor.{u, 0}.obj A ⟶ A') [IsIso Ψ]
    (f : SSet.uliftFunctor.{u, 0}.obj B ⟶ B') [IsIso f] (g : A ⟶ B) (g' : A' ⟶ B')
    (hg : Ψ ≫ g' = SSet.uliftFunctor.{u, 0}.map g ≫ f) (P₀ : A _⦋0⦌ → Prop)
    (P : A' _⦋0⦌ → Prop) (hP : ∀ c, P (Ψ.app _ ⟨c⟩) ↔ P₀ c)
    (h : SSet.IsCofinal ((A.fullSubcomplex_o P₀).ι ≫ g)) :
    SSet.IsCofinal ((A'.fullSubcomplex_o P).ι ≫ g') := by
  let Φ : SSet.uliftFunctor.{u, 0}.obj (A.fullSubcomplex_o P₀ : SSet.{0}) ⟶
      (A'.fullSubcomplex_o P : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.uliftFunctor.{u, 0}.map (A.fullSubcomplex_o P₀).ι ≫ Ψ) (by
      rintro m - ⟨x, rfl⟩ i
      exact Eq.mp (congrArg P (NatTrans.naturality_apply Ψ
        (SimplexCategory.const ⦋0⦌ m.unop i).op ⟨x.down.1⟩)) ((hP _).2 (x.down.2 i)))
  have : ∀ m, IsIso (Φ.app m) := fun m => by
    have hΨ := (isIso_iff_bijective (Ψ.app m)).1 inferInstance
    refine (isIso_iff_bijective _).2 ⟨fun x x' h => ?_, fun w => ?_⟩
    · exact ULift.ext _ _ (Subtype.ext (congrArg ULift.down (hΨ.1 (congrArg Subtype.val h :))))
    · obtain ⟨⟨c⟩, hc⟩ := hΨ.2 w.1
      refine ⟨⟨⟨c, fun i => (hP _).1 ?_⟩⟩, Subtype.ext hc⟩
      exact Eq.mp (congrArg P ((congrArg (A'.map (SimplexCategory.const ⦋0⦌ m.unop i).op)
        hc.symm).trans (NatTrans.naturality_apply Ψ (SimplexCategory.const ⦋0⦌ m.unop i).op
          ⟨c⟩).symm)) (w.2 i)
  have : IsIso Φ := NatIso.isIso_of_isIso_app _
  refine (isCofinal_of_isIso_map Φ).of_comp ?_
  have e : Φ ≫ (A'.fullSubcomplex_o P).ι ≫ g' =
      SSet.uliftFunctor.{u, 0}.map ((A.fullSubcomplex_o P₀).ι ≫ g) ≫ f := by
    refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ?_
    rw [Category.assoc, hg, Functor.map_comp, Category.assoc]
  rw [e]
  exact h.uliftFunctor_map.comp (isCofinal_of_isIso_map f)

variable {X : SSet.{0}} {O : SSet.{u}} (f : SSet.uliftFunctor.{u, 0}.obj X ⟶ O) (x : X _⦋0⦌)

/-- The slice over a vertex in a larger universe, along a map. -/
def uliftSliceMap : SSet.uliftFunctor.{u, 0}.obj (fullSlice x (fun _ => True) : SSet.{0}) ⟶
    SSet.overVertex (f.app (op ⦋0⦌) ⟨x⟩) where
  app m := ↾fun σ => ⟨f.app (op ⦋m.unop.len + 1⦌) ⟨σ.down.1.1⟩,
    (NatTrans.naturality_apply f _ _).symm.trans
      (congrArg (f.app (op ⦋0⦌)) (congrArg ULift.up σ.down.1.2))⟩
  naturality m m' g := by
    refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
    exact NatTrans.naturality_apply f (SSet.overVertex.extendLast g.unop).op ⟨σ.down.1.1⟩

theorem uliftSliceMap_forget : uliftSliceMap f x ≫ SSet.overVertex.forget _ =
    SSet.uliftFunctor.{u, 0}.map ((fullSlice x fun _ => True).ι ≫ SSet.overVertex.forget x) ≫
      f := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
  exact (NatTrans.naturality_apply f _ _).symm

theorem isIso_uliftSliceMap [IsIso f] : IsIso (uliftSliceMap f x) := by
  have hf : ∀ m, Function.Bijective (f.app m) := fun m => (isIso_iff_bijective _).1 inferInstance
  have : ∀ m, IsIso ((uliftSliceMap f x).app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun σ τ h => ULift.ext _ _ (Subtype.ext (Subtype.ext
      (congrArg ULift.down ((hf _).1 (congrArg Subtype.val h :))))), fun ⟨τ, hτ⟩ => by
      obtain ⟨⟨σ⟩, rfl⟩ := (hf _).2 τ
      exact ⟨⟨⟨⟨σ, congrArg ULift.down ((hf _).1 ((NatTrans.naturality_apply f _ _).trans hτ))⟩,
        fun _ => trivial⟩⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

end Transport

variable {O : SSet.{u}} (ψ : LittleCubesOperad.lift.{u} d ⟶ O) [IsIso ψ] (t : O ⟶ NFin.{u})

/-- Fine arrows out of a vertex are cofinal in a slice over a copy of the little cubes. -/
theorem isCofinal_fineLegs (hd : 0 < d) (ht : ψ ≫ t = LittleCubesOperad.liftProj.{u} d)
    (a : O _⦋0⦌) (s : (SSet.overVertex a) _⦋0⦌) :
    SSet.IsCofinal (((altSlice (SSet.const s :
      (Δ[0] : SSet.{u}) ⟶ SSet.overVertex a)).fullSubcomplex_o
        fun c => legClass (SSet.overVertex.forget a ≫ t) IsFineIndex c).ι ≫
          altSlice.forget _) := by
  obtain ⟨⟨y⟩, rfl⟩ := ((isIso_iff_bijective (ψ.app (op ⦋0⦌))).1 inferInstance).2 a
  let f := uliftSliceMap.{u} (X := SimplicialNerve (CubeFam d)) ψ y
  have : IsIso f := @isIso_uliftSliceMap _ _ ψ y ‹IsIso ψ›
  obtain ⟨⟨s₀⟩, rfl⟩ := ((isIso_iff_bijective (f.app (op ⦋0⦌))).1 inferInstance).2 s
  let p : (Δ[0] : SSet.{0}) ⟶ (fullSlice y (fun _ => True) : SSet.{0}) := SSet.const s₀
  let K₀ := (altSlice p).fullSubcomplex_o fun c => legClass (littleIndex y) IsFineIndex c
  let K := (altSlice (SSet.const (f.app _ ⟨s₀⟩) :
      (Δ[0] : SSet.{u}) ⟶ SSet.overVertex (ψ.app (op ⦋0⦌) ⟨y⟩))).fullSubcomplex_o
    fun c => legClass (SSet.overVertex.forget _ ≫ t) IsFineIndex c
  let v : SSet.uliftFunctor.{u, 0}.obj (Δ[0] : SSet.{0}) ≅ (Δ[0] : SSet.{u}) :=
    SSet.Ulift.simplexIso ⦋0⦌
  have hv : (v.inv ≫ SSet.uliftFunctor.{u, 0}.map p) ≫ f = SSet.const (f.app _ ⟨s₀⟩) := by
    refine Eq.trans (congrArg (· ≫ f) (?_ : _ = SSet.const (X := (Δ[0] : SSet.{u}))
      (Y := SSet.uliftFunctor.{u, 0}.obj (fullSlice y (fun _ => True) : SSet.{0}))
        ⟨s₀⟩)) (SSet.const_comp _ f)
    rfl
  let Ψ : SSet.uliftFunctor.{u, 0}.obj (altSlice p) ⟶ altSlice (SSet.const (f.app _ ⟨s₀⟩) :
      (Δ[0] : SSet.{u}) ⟶ SSet.overVertex (ψ.app (op ⦋0⦌) ⟨y⟩)) :=
    (altSlice.uliftIso p).hom ≫ altSliceReindex v.inv _ ≫ altSlice.postcomp f hv
  have : IsIso Ψ := by
    have h₁ := isIso_altSliceReindex v.symm (SSet.uliftFunctor.{u, 0}.map p)
    have h₂ := altSlice.isIso_postcomp f hv
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h₁ h₂)
  have hleg : ∀ c : (altSlice p) _⦋0⦌,
      legClass (SSet.overVertex.forget (ψ.app (op ⦋0⦌) ⟨y⟩) ≫ t) IsFineIndex
        (Ψ.app _ ⟨c⟩) ↔ legClass (littleIndex y) IsFineIndex c := fun c => by
    let E := altSlice.legEdge c (SSet.stdSimplex.obj₀Equiv.symm 0)
    have h₁ : altSlice.legEdge (Ψ.app _ ⟨c⟩) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        f.app _ ⟨E⟩ := by
      rfl
    have h₂ : (SSet.overVertex.forget _).app _ (f.app _ ⟨E⟩) =
        ψ.app _ ⟨(SSet.overVertex.forget y).app _ E.1⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (uliftSliceMap_forget ψ y) _) _
    have h₃ : t.app _ (ψ.app _ ⟨(SSet.overVertex.forget y).app _ E.1⟩) =
        (LittleCubesOperad.liftProj.{u} d).app _ ⟨(SSet.overVertex.forget y).app _ E.1⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app ht _) _
    refine (iff_of_eq (congrArg IsFineIndex ((congrArg (t.app _)
      ((congrArg ((SSet.overVertex.forget _).app _) h₁).trans h₂)).trans h₃))).trans ?_
    exact Iff.rfl
  have hΨf : Ψ ≫ altSlice.forget _ =
      SSet.uliftFunctor.{u, 0}.map (altSlice.forget p) ≫ f := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun c => ?_
    rfl
  exact isCofinal_fullPart_ulift Ψ f _ _ hΨf _ _ hleg (isCofinal_littleFine hd s₀)

/-- **Fine factorisations.** In positive dimension the factorisations with fine first leg of an
arrow of families of single cubes are cofinal in the slice over its target. -/
theorem isCofinal_fineSlice (hd : 0 < d)
    {σ : (Δ[0] : SSet.{u}) ⟶ (singleCubes.{u} d : SSet.{u})}
    (h : (Squares.cells (𝟙 _) σ) _⦋0⦌) :
    SSet.IsCofinal ((Canon.RelativeExtension.slice (ArrowLabels.IsFine
        ((singleCubes.{u} d).ι ≫ cubeFamilies.proj.{u} d)) h).ι ≫
      SSet.overVertex.mapTo (altSlice.forget (σ ≫ 𝟙 _)) h) := by
  have := quasicategory_cubeFamilies.{u} d
  have : SSet.Quasicategory (singleCubes.{u} d : SSet.{u}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  have : NFin.{u}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{u}).IsStrictSegal
  obtain ⟨s, hs⟩ := isCofinal_legSlice ((singleCubes.{u} d).ι ≫ cubeFamilies.proj.{u} d)
    IsFineIndex h
  have := isIso_littleToSingles.{u} (n := d)
  exact hs (isCofinal_fineLegs (littleToSingles.{u} d) _ hd littleToSingles_proj _ s)

end FieldTheoryResults.DefectTriple

end
