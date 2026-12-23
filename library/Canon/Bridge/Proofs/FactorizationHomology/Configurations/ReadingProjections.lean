/-
The projections of families of planes in the reading of a disk algebra.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Canonical
import Canon.Bridge.Proofs.FactorizationHomology.Products.SymMon
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Surfaces

/-!
# The projections in the reading of a disk algebra

The morphism that keeps one plane of a family is coCartesian, so a disk algebra sends it to a
morphism of families of categories with universal coordinates.  Over the index map that keeps one
member these are equivalences followed by the projection to that member, so the readings of the
projections of a family of planes are jointly an equivalence.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_pi'_of_isUniversalHom`: morphisms with universal
  coordinates that keep one member each are jointly an equivalence.
* `FactorizationHomology.Bridge.isDiskFamily_planes`: the families of planes are families of
  unions of disks.
* `FactorizationHomology.Bridge.isEquivalence_readProjections`: the readings of the projections
  are jointly an equivalence.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite PrTensor PrTensor.PrOp.Fam
  InfinityCat InfinityCat.OperadicNerve Set

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k]

/-- A universal functor between two categories tested by their identities is an equivalence. -/
theorem IsUniversal.isEquivalence_of_idTests {P Q : Pr.{w, w, w+1} k} {F : P.carrier ⥤ Q.carrier}
    (hF : IsUniversal (idTests P) (idTests Q) F) : F.IsEquivalence := by
  have hid : ∀ R : Pr.{w, w, w+1} k, Canon.IsCocontinuousLinear k (𝟭 R.carrier) := fun _ =>
    ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨G, hG, ⟨e⟩⟩ := hF.exists_factor (D := P) (F := 𝟭 P.carrier) (isTested_id_iff.2 (hid P))
  have hF' : Canon.IsCocontinuousLinear k F :=
    isCocontinuousLinear_of_iso (Functor.rightUnitor F)
      (isTested_id_iff.1 (hF.tested (isTested_id_iff.2 (hid Q))))
  have hGF : IsTested (idTests Q) (G ⋙ F) :=
    isTested_id_iff.2 (isCocontinuousLinear_comp (isTested_id_iff.1 hG) hF')
  obtain ⟨e', -⟩ := hF.exists_iso hGF (isTested_id_iff.2 (hid Q))
    ((Functor.associator F G F).symm ≪≫ Functor.isoWhiskerRight e F ≪≫ Functor.leftUnitor F ≪≫
      (Functor.rightUnitor F).symm)
  exact (CategoryTheory.Equivalence.mk F G e.symm e').isEquivalence_functor

/-- A universal functor of one variable, written as a product over a type with one element, is an
equivalence. -/
theorem IsUniversal.isEquivalence_of_unique {J : Type} [DecidableEq J] (i : J)
    (hi : ∀ j, j = i) {C : J → Pr.{w, w, w+1} k} {Q : Pr.{w, w, w+1} k}
    {T : (∀ j, (C j).carrier) ⥤ Q.carrier}
    (hT : IsUniversal (piTests fun j => idTests (C j)) (idTests Q) T) : T.IsEquivalence := by
  let x : ∀ j, (C j).carrier := fun j => (nonempty_carrier (C j)).some
  have h₁ : PrTensor.single x i ⋙ Pi.eval (fun j => (C j).carrier) i = 𝟭 _ :=
    single_comp_eval_self x i
  have hs : ∀ y : ∀ j, (C j).carrier, PrTensor.single y i = PrTensor.single x i := fun y =>
    Functor.pi_ext _ _ fun j => by
      obtain rfl := hi j
      rw [single_comp_eval_self, single_comp_eval_self]
  have h₂ : Pi.eval (fun j => (C j).carrier) i ⋙ PrTensor.single x i = 𝟭 _ :=
    Functor.pi_ext _ _ fun j => by
      obtain rfl := hi j
      rw [Functor.assoc, single_comp_eval_self]
      rfl
  let e : (C i).carrier ≌ ∀ j, (C j).carrier :=
    CategoryTheory.Equivalence.mk (PrTensor.single x i) (Pi.eval (fun j => (C j).carrier) i)
      (eqToIso h₁.symm) (eqToIso h₂)
  have he : IsUniversal (idTests (C i)) (piTests fun j => idTests (C j)) e.functor :=
    IsUniversal.of_equivalence e fun D G => by
      rw [isTested_pi_iff]
      refine ⟨fun h => h i x, fun h j y => ?_⟩
      obtain rfl := hi j
      rw [hs y]
      exact h
  have := (he.comp hT).isEquivalence_of_idTests
  exact Functor.isEquivalence_of_comp_left e.functor T

/-- Morphisms to one-member families with universal coordinates, each keeping one member and
together all, are jointly an equivalence. -/
theorem isEquivalence_pi'_of_isUniversalHom {X Y : PrOp.Fam.{w} k} (hY : Y.1 = 1) {J : Type}
    (σ : J ≃ Fin X.1) (f : J → (X ⟶ Y)) (hU : ∀ j, IsUniversalHom (f j))
    (hf : ∀ j i y, Hom.index (f j) i = some y ↔ i = σ j) :
    (Functor.pi' fun j => Hom.functor (f j)).IsEquivalence := by
  obtain ⟨n, Q⟩ := Y
  obtain rfl : n = 1 := hY
  have hev : Pi.eval (fun y : Fin 1 => (Q y).carrier) 0 ⋙
      PrTensor.single (fun y => (nonempty_carrier (Q y)).some) 0 = 𝟭 _ :=
    Functor.pi_ext _ _ fun y => by
      obtain rfl : y = 0 := Subsingleton.elim y 0
      rw [Functor.assoc, single_comp_eval_self]
      rfl
  have key : ∀ j, ∃ E : (X.2 (σ j)).carrier ⥤ (∀ y, (Q y).carrier), E.IsEquivalence ∧
      Hom.functor (f j) = Pi.eval (fun i => (X.2 i).carrier) (σ j) ⋙ E := fun j => by
    obtain ⟨T, hT, hTeq⟩ := hU j 0
    let i₀ : {i : Fin X.1 // Hom.index (f j) i = some (0 : Fin 1)} := ⟨σ j, (hf j _ 0).2 rfl⟩
    have hi₀ : ∀ i : {i : Fin X.1 // Hom.index (f j) i = some (0 : Fin 1)}, i = i₀ := fun i =>
      Subtype.ext ((hf j _ 0).1 i.2)
    let x : ∀ i : {i : Fin X.1 // Hom.index (f j) i = some (0 : Fin 1)}, (X.2 i.1).carrier :=
      fun i => (nonempty_carrier (X.2 i.1)).some
    have hs₁ : PrTensor.single x i₀ ⋙ Pi.eval (fun i => (X.2 i.1).carrier) i₀ = 𝟭 _ :=
      single_comp_eval_self x i₀
    have hs₂ : Pi.eval (fun i : {i : Fin X.1 // Hom.index (f j) i = some (0 : Fin 1)} =>
        (X.2 i.1).carrier) i₀ ⋙ PrTensor.single x i₀ = 𝟭 _ :=
      Functor.pi_ext _ _ fun i => by
        obtain rfl := hi₀ i
        rw [Functor.assoc, single_comp_eval_self]
        rfl
    have := hT.isEquivalence_of_unique i₀ hi₀
    have : (PrTensor.single x i₀).IsEquivalence :=
      (CategoryTheory.Equivalence.mk _ _ (eqToIso hs₁.symm) (eqToIso hs₂)).isEquivalence_functor
    have : (PrTensor.single (fun y => (nonempty_carrier (Q y)).some) (0 : Fin 1)).IsEquivalence :=
      (CategoryTheory.Equivalence.mk _ _ (eqToIso (single_comp_eval_self
        (fun y => (nonempty_carrier (Q y)).some) (0 : Fin 1)).symm)
        (eqToIso hev)).isEquivalence_functor
    refine ⟨(PrTensor.single x i₀ ⋙ T) ⋙
      PrTensor.single (fun y => (nonempty_carrier (Q y)).some) (0 : Fin 1), inferInstance, ?_⟩
    calc Hom.functor (f j)
        = Hom.functor (f j) ⋙ 𝟭 _ := rfl
      _ = (Hom.functor (f j) ⋙ Pi.eval (fun y : Fin 1 => (Q y).carrier) 0) ⋙
          PrTensor.single (fun y => (nonempty_carrier (Q y)).some) 0 := by
        rw [Functor.assoc, hev]
      _ = (Pi.comap (fun i => (X.2 i).carrier)
            (Subtype.val : {i : Fin X.1 // Hom.index (f j) i = some (0 : Fin 1)} → _) ⋙
          ((Pi.eval (fun i => (X.2 (Subtype.val i)).carrier) i₀ ⋙ PrTensor.single x i₀) ⋙ T)) ⋙
            PrTensor.single (fun y => (nonempty_carrier (Q y)).some) 0 := by
        rw [hs₂, Functor.id_comp]
        exact congrArg (· ⋙ _) hTeq
      _ = _ := rfl
  choose E hE hEeq using key
  have : (Functor.pi E).IsEquivalence := by
    have := hE
    exact (CategoryTheory.Equivalence.pi fun j => (E j).asEquivalence).isEquivalence_functor
  have : (Pi.comap (fun i => (X.2 i).carrier) σ).IsEquivalence :=
    (Pi.equivalenceOfEquiv (fun i => (X.2 i).carrier) σ).isEquivalence_inverse
  rw [show (Functor.pi' fun j => Hom.functor (f j)) =
    Pi.comap (fun i => (X.2 i).carrier) σ ⋙ Functor.pi E from
      Functor.pi_ext _ _ fun j => hEeq j]
  infer_instance

/-- The families of planes are families of unions of disks. -/
theorem isDiskFamily_planes (n : ℕ) : IsDiskFamily.{w} (Disk2Op.planes.{w + 1} n) :=
  fun _ => Disk2Op.isDiskUnion_plane

/-- The morphism that keeps one plane is coCartesian among disks. -/
theorem isCoCartesianEdge_partEdge_projectHom {n : ℕ} (j : Fin n) :
    IsCoCartesianEdge ((Disk2Op.{w + 1} false false).ι ≫ (Mfld2Op.{w + 1} false).2)
      (partEdge (P := fullPart IsDiskFamily.{w}) (X := planesObj isDiskFamily_planes n)
        (Y := planesObj isDiskFamily_planes 1) (projectHom j)).edge := by
  refine isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
    (isCoCartesianEdge_edge_of_forall_isDisjointUnion (projectHom.{w + 1} j) fun q inc hinc => ?_)
  have hi : ∀ i, i = j → (projectHom.{w + 1} j).1 i = Sum.inr ⟨q, 𝟙 _⟩ := fun i e => by
    have h : ∃ _ : Fin 1, j = i := ⟨0, e.symm⟩
    exact (dif_pos h).trans (congrArg (fun p : Fin 1 => (Sum.inr ⟨p, 𝟙 _⟩ :
      OperadicNerve.Fam.Component (Disk2Op.planes.{w + 1} n) (Disk2Op.planes.{w + 1} 1) i))
        (Subsingleton.elim _ q))
  have hmem : ∀ i, Fam.Hom.index (projectHom.{w + 1} j) i = some q → i = j := fun i h => by
    by_contra hne
    rw [index_projectHom, if_neg hne] at h
    cases h
  have hj : Fam.Hom.index (projectHom.{w + 1} j) j = some q := by
    rw [index_projectHom, if_pos rfl, Subsingleton.elim (0 : Fin 1) q]
  obtain rfl : inc = fun _ => 𝟙 (Surface.plane.{w + 1} false) := funext fun i =>
    (eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hinc i).symm.trans (hi i.1 (hmem i.1 i.2))))).2)
  have hS : Subsingleton {i : Fin n // Fam.Hom.index (projectHom.{w + 1} j) i = some q} :=
    ⟨fun a b => Subtype.ext ((hmem a.1 a.2).trans (hmem b.1 b.2).symm)⟩
  have hid : ∀ x, (Surface.forget.{w + 1} false).map (𝟙 (Surface.plane.{w + 1} false)) x = x :=
    fun x => by rw [(Surface.forget false).map_id]; rfl
  refine ⟨fun _ => by rw [(Surface.forget false).map_id]; exact Function.injective_id,
    fun a b h => absurd (hS.elim a b) h, eq_univ_of_forall fun x => mem_iUnion.2
      ⟨⟨j, hj⟩, ⟨x, hid x⟩⟩, fun Z => ?_, fun Z f _ _ => ?_⟩
  · exact Topology.IsEmbedding.of_comp (continuous_pi fun _ =>
      InfinityCat.continuous_precomp (Surface.continuous_comp.{w + 1} false) _ Z)
      (continuous_apply ⟨j, hj⟩) (by
        simp only [Function.comp_def, Category.id_comp]
        exact Topology.IsEmbedding.id)
  · refine ⟨f ⟨j, hj⟩, fun i => ?_⟩
    obtain rfl : i = ⟨j, hj⟩ := hS.elim _ _
    exact Category.id_comp _

/-- The readings of the projections of a family of planes are jointly an equivalence. -/
theorem isEquivalence_readProjections {k : Type w} [CommRing k]
    {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (hA : IsDiskAlgebra false false (PrOp.proj k) A) (n : ℕ) :
    (Functor.pi' fun j : Fin n => planesMap (readFunctor (diskData A))
      (isDiskFamily_planes.{w}) (projectHom j)).IsEquivalence := by
  have h₁ : (readObj (diskData A) (planesObj isDiskFamily_planes 1)).1 = 1 :=
    card_readObj (diskData_proj hA) _
  have hn : (readObj (diskData A) (planesObj isDiskFamily_planes n)).1 = n :=
    card_readObj (diskData_proj hA) _
  refine isEquivalence_pi'_of_isUniversalHom h₁ (finCongr hn.symm)
    (fun j => readHom (diskData A) (projectHom j)) (fun j => ?_) fun j i y => ?_
  · refine isUniversalHom_of_isSymMonFunctor hA.2 (isCoCartesianEdge_partEdge_projectHom j) _ ?_
    let e := partEdge (P := fullPart IsDiskFamily.{w}) (X := planesObj isDiskFamily_planes n)
      (Y := planesObj isDiskFamily_planes 1) (projectHom j)
    exact (congrArg (fun F : (familyPart IsDiskFamily.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k =>
      F.app (op ⦋1⦌) e.edge) (CellMap.toHom_ofHom (k := k) A).symm).trans
        ((diskData A).toHom_app_edge e)
  · obtain ⟨i, rfl⟩ := (finCongr hn.symm).surjective i
    have h := index_readHom (diskData_proj hA) (X := planesObj isDiskFamily_planes n)
      (Y := planesObj isDiskFamily_planes 1) (projectHom j) i
    replace h := h.trans (index_projectHom j i)
    rw [(finCongr hn.symm).apply_eq_iff_eq]
    constructor
    · intro e
      by_contra hne
      rw [if_neg hne] at h
      simp only [finCongr_apply] at e
      rw [e] at h
      cases h
    · rintro rfl
      rw [if_pos rfl] at h
      obtain ⟨y', hy', -⟩ := Option.map_eq_some_iff.1 h
      have : Subsingleton (Fin (readObj (diskData A) (planesObj isDiskFamily_planes 1)).1) := by
        rw [h₁]; infer_instance
      exact hy'.trans (congrArg some (Subsingleton.elim _ _))

end FactorizationHomology.Bridge

end
