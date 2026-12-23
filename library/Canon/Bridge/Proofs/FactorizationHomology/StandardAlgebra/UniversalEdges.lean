import Canon.Bridge.Proofs.FactorizationHomology.Beta.PowerTensor
import Canon.Bridge.Proofs.FactorizationHomology.Products.CoCartesian
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.DiskUnions
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardChoice
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition

/-!
# Universal morphisms of representations of powers

* `FactorizationHomology.Bridge.isUniversalHom_comp`, `isUniversalHom_of_cancel`: morphisms with
  universal coordinates compose and cancel;
* `isUniversalHom_coordwise`: member by member equivalences have universal coordinates;
* `isUniversalHom_repHom`: so have the representations of a morphism of families of sets with
  bijective fibres.
-/

universe w

open CategoryTheory Limits Simplicial Opposite PrTensor PrTensor.PrOp.Fam InfinityCat
open Canon (AlgebraicRep affineGroupPoints)
open Canon.AlgebraicRep (restrict listTensorFunctor powerEval)

noncomputable section

namespace FactorizationHomology.Bridge

section Calculus

variable {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}

/-- A composite, up to isomorphism, of morphisms with universal coordinates has universal
coordinates. -/
theorem isUniversalHom_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hf : IsUniversalHom f)
    (hg : IsUniversalHom g) (a : h ⟶ f ≫ g) : IsUniversalHom h := by
  refine isUniversalHom_of_isCoCartesianEdge h ?_
  rw [← PrOp.δ_one_triangle f g a]
  refine IsCoCartesianEdge.comp_triangle PrOp.innerFibration_proj _ ?_ ?_
  · rw [PrOp.δ_two_triangle]
    exact hf.isCoCartesianEdge
  · rw [PrOp.δ_zero_triangle]
    exact hg.isCoCartesianEdge

/-- When a composite and its first part have universal coordinates, so has the second. -/
theorem isUniversalHom_of_cancel {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hf : IsUniversalHom f)
    (hh : IsUniversalHom h) (a : h ⟶ f ≫ g) : IsUniversalHom g := by
  refine isUniversalHom_of_isCoCartesianEdge g ?_
  rw [← PrOp.δ_zero_triangle f g a]
  refine IsCoCartesianEdge.of_triangle PrOp.innerFibration_proj _ ?_ ?_
  · rw [PrOp.δ_two_triangle]
    exact hf.isCoCartesianEdge
  · rw [PrOp.δ_one_triangle]
    exact hh.isCoCartesianEdge

/-- The evaluation at the only variable is universal. -/
theorem isUniversal_eval_of_subsingleton {J : Type} [DecidableEq J] (C : J → Pr.{w, w, w+1} k)
    (s₀ : J) (hs : ∀ s, s = s₀) :
    IsUniversal (piTests fun s => idTests (C s)) (idTests (C s₀))
      (Pi.eval (fun s => (C s).carrier) s₀) := by
  let x : ∀ s, (C s).carrier := fun s => (nonempty_carrier (C s)).some
  let T := Pi.eval (fun s => (C s).carrier) s₀
  have e : PrTensor.single x s₀ ⋙ T = 𝟭 _ := single_comp_eval_self x s₀
  have e' : T ⋙ PrTensor.single x s₀ = 𝟭 _ := Functor.pi_ext _ _ fun s => by
    obtain rfl := hs s
    rw [Functor.assoc, single_comp_eval_self]
    rfl
  refine IsUniversal.of_equivalence (CategoryTheory.Equivalence.mk T (PrTensor.single x s₀)
    (eqToIso e'.symm) (eqToIso e)) fun D G => ?_
  change IsTested _ G ↔ IsTested _ (T ⋙ G)
  rw [isTested_pi_iff]
  refine ⟨fun h s y => ?_, fun h => ?_⟩
  · obtain rfl := hs s
    rw [← Functor.assoc, single_comp_eval_self]
    exact h
  · have h' := h s₀ x
    rw [← Functor.assoc, e] at h'
    exact h'

/-- Member by member universal functors give a morphism with universal coordinates. -/
theorem isUniversalHom_coordwise {m : ℕ} {C D : Fin m → Pr.{w, w, w+1} k}
    {F : ∀ i, (C i).carrier ⥤ (D i).carrier} {h₁ : ∀ i, (F i).Additive}
    {h₂ : ∀ i, (F i).Linear k} {h₃ : ∀ i, PreservesColimitsOfSize.{w, w} (F i)}
    (hF : ∀ i, IsUniversal (idTests (C i)) (idTests (D i)) (F i)) :
    IsUniversalHom (coordwise F h₁ h₂ h₃) := fun j =>
  ⟨Pi.eval (fun i : {i : Fin m // some i = some j} => (C i.1).carrier) ⟨j, rfl⟩ ⋙ F j,
    (isUniversal_eval_of_subsingleton (fun i : {i : Fin m // some i = some j} => C i.1) ⟨j, rfl⟩
      fun s => Subtype.ext (Option.some_injective _ s.2)).comp (hF j), rfl⟩

/-- The identity has universal coordinates. -/
theorem isUniversalHom_id : IsUniversalHom (𝟙 X) := by
  let I := coordwise (C := X.2) (D := X.2) (fun _ => 𝟭 _) (fun _ => inferInstance)
    (fun _ => inferInstance) fun _ => inferInstance
  have hI : IsUniversalHom I := isUniversalHom_coordwise fun i => IsUniversal.id (idTests (X.2 i))
  exact isUniversalHom_of_cancel hI hI (eqToHom (Category.comp_id I).symm)

/-- An isomorphic morphism has universal coordinates too. -/
theorem isUniversalHom_of_iso {f g : X ⟶ Y} (hf : IsUniversalHom f) (a : g ⟶ f) :
    IsUniversalHom g :=
  isUniversalHom_comp hf isUniversalHom_id (a ≫ eqToHom (Category.comp_id f).symm)

/-- A morphism whose coordinates are isomorphic to universal functors has universal
coordinates. -/
theorem isUniversalHom_of_coord (f : X ⟶ Y) {α : Fin X.1 → Option (Fin Y.1)}
    (hα : Hom.index f = α) (T : ∀ j, (∀ i : {i // α i = some j}, X.cat i.1) ⥤ Y.cat j)
    (hT : ∀ j, IsUniversal (piTests fun i : {i // α i = some j} => idTests (X.2 i.1))
      (idTests (Y.2 j)) (T j))
    (θ : ∀ j, Nonempty (Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) j ≅
      Pi.comap (fun i => X.cat i) Subtype.val ⋙ T j)) : IsUniversalHom f := by
  let h : X ⟶ Y := Hom.mk' α T fun j => isTested_multi_iff.1
    ((hT j).tested (G := 𝟭 (Y.2 j).carrier)
      (isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩))
  exact isUniversalHom_of_iso (f := h) (fun j => ⟨T j, hT j, rfl⟩)
    ⟨NatIso.pi' fun j => (θ j).some, fst_eq_of_index_eq hα⟩

end Calculus

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- A member equivalence is universal. -/
theorem MemberEquiv.isUniversal_functor {C D : Pr.{w, w, w+1} k} (E : MemberEquiv C D) :
    IsUniversal (idTests C) (idTests D) E.functor :=
  isUniversal_of_isCocontinuousLinear
    (CategoryTheory.Equivalence.mk E.functor E.inverse E.unitIso.symm E.counitIso)
    ⟨E.functor_mem.1, E.functor_mem.2.1, E.functor_mem.2.2⟩

/-- The converse functor is universal. -/
theorem MemberEquiv.isUniversal_inverse {C D : Pr.{w, w, w+1} k} (E : MemberEquiv C D) :
    IsUniversal (idTests D) (idTests C) E.inverse :=
  isUniversal_of_isCocontinuousLinear
    (CategoryTheory.Equivalence.mk E.inverse E.functor E.counitIso.symm E.unitIso)
    ⟨E.inverse_mem.1, E.inverse_mem.2.1, E.inverse_mem.2.2⟩

theorem isUniversalHom_stdTo (a : Tagged.{w}) : IsUniversalHom (stdTo k H a) := by
  rcases a with X | n
  · exact isUniversalHom_id
  · exact isUniversalHom_coordwise (h₁ := fun i => (stdEquiv k H n i).functor_mem.1)
      (h₂ := fun i => (stdEquiv k H n i).functor_mem.2.1)
      (h₃ := fun i => (stdEquiv k H n i).functor_mem.2.2)
      fun i => (stdEquiv k H n i).isUniversal_functor k

theorem isUniversalHom_stdBack (a : Tagged.{w}) : IsUniversalHom (stdBack k H a) := by
  rcases a with X | n
  · exact isUniversalHom_id
  · exact isUniversalHom_coordwise (h₁ := fun i => (stdEquiv k H n i).inverse_mem.1)
      (h₂ := fun i => (stdEquiv k H n i).inverse_mem.2.1)
      (h₃ := fun i => (stdEquiv k H n i).inverse_mem.2.2)
      fun i => (stdEquiv k H n i).isUniversal_inverse k

/-- Comodules at each of `N` members with one point. -/
abbrev pointsHom (N : ℕ) :
    PrOp.Fam.of (fun _ : Fin N => comodPr k H) ⟶ repFam k H (stdComp.{w} N) :=
  coordwise (fun _ => toPow k H) (fun _ => (pointEquiv k H).functor_mem.1)
    (fun _ => (pointEquiv k H).functor_mem.2.1) fun _ => (pointEquiv k H).functor_mem.2.2

/-- The representations of a morphism out of members with one point with bijective fibres. -/
theorem isUniversalHom_repHom_std {N : ℕ} {X : CompFam.{w}} (u : stdComp.{w} N ⟶ X)
    (hu : IsFibreBijective u) : IsUniversalHom (repHom k H u) := by
  have hE : IsUniversalHom (pointsHom k H N) :=
    isUniversalHom_coordwise fun _ => (pointEquiv k H).isUniversal_functor k
  refine isUniversalHom_of_cancel hE (h := pointsHom k H N ≫ repHom k H u) ?_ (𝟙 _)
  have hidx : Hom.index (pointsHom k H N ≫ repHom k H u) = u.index :=
    funext fun i => (Hom.index_comp _ _ i).trans (by rfl)
  let e (j : Fin X.card) (i : {i : Fin N // u.index i = some j}) : X.comp j :=
    u.map i.1 j i.2 PUnit.unit
  have he : ∀ j, Function.Bijective (e j) := fun j =>
    (hu.bijective_map j).comp
      (f := fun i : {i : Fin N // u.index i = some j} =>
        (⟨i, PUnit.unit⟩ : Σ i : {i // u.index i = some j}, (stdComp.{w} N).comp i.1))
      ⟨fun i i' h => congrArg Sigma.fst h, fun p => ⟨p.1, rfl⟩⟩
  refine isUniversalHom_of_coord _ hidx
    (fun j => powerTensor k H (e j) (CompFam.fibreList u j)) (fun j => ?_) fun j => ⟨?_⟩
  · have := X.finite j
    exact isUniversal_powerTensor k H (e j) (CompFam.fibreList u j) (he j)
      (CompFam.nodup_fibreList u j) (CompFam.mem_fibreList u j)
  · let F (i : {i : Fin N // u.index i = some j}) :=
      Pi.eval (fun _ : {i : Fin N // u.index i = some j} => Comod.{w, w, w} k H) i ⋙ toPow k H ⋙
        restrict (memberMap k H u i)
    have hmap : ∀ i, powerEval (affineGroupPoints k H) (X.comp j) (e j i) =
        memberMap k H u i ≫ pointProj (affineGroupPoints k H) := fun i =>
      NatTrans.ext (funext fun _ => rfl)
    let θ : ∀ i, F i ≅ Pi.eval (fun _ => Comod.{w, w, w} k H) i ⋙ comodToRep k H ⋙
        restrict (powerEval (affineGroupPoints k H) (X.comp j) (e j i)) := fun i =>
      NatIso.ofComponents (fun x => restrictCompIso _ _ (hmap i) ((comodToRep k H).obj (x i)))
        fun _ => Canon.AlgebraicRep.hom_ext rfl
    let φ : Functor.pi' F ≅ Functor.pi' fun i : {i : Fin N // u.index i = some j} =>
        Pi.eval (fun _ => Comod.{w, w, w} k H) i ⋙ comodToRep k H ⋙
          restrict (powerEval (affineGroupPoints k H) (X.comp j) (e j i)) :=
      NatIso.ofComponents (fun x => Pi.isoMk fun i => (θ i).app x)
        fun g => funext fun i => (θ i).hom.naturality g
    exact Functor.isoWhiskerLeft (Pi.comap (fun _ : Fin N => Comod.{w, w, w} k H) Subtype.val)
      (Functor.isoWhiskerRight φ (listTensorFunctor _ (CompFam.fibreList u j)))

/-- The representations of a morphism of families of sets with bijective fibres have universal
coordinates. -/
theorem isUniversalHom_repHom {X Y : CompFam.{w}} (f : X ⟶ Y) (hf : IsFibreBijective f) :
    IsUniversalHom (repHom k H f) := by
  have := X.finite
  let N := Nat.card (Σ i, X.comp i)
  let e : (Σ i, X.comp i) ≃ Fin N := Finite.equivFin _
  let u : stdComp.{w} N ⟶ X :=
    ⟨fun a => some (e.symm a).1,
      fun a _ h _ => Option.some_injective _ h ▸ (e.symm a).2⟩
  have hu : IsFibreBijective u := fun y => by
    have hy : Sends u ⟨e y, PUnit.unit⟩ y := by
      have : ∀ (z : Σ i, X.comp i), z = y → ∃ h : some z.1 = some y.1,
          (Option.some_injective _ h ▸ z.2 : X.comp y.1) = y.2 := by
        rintro z rfl
        exact ⟨rfl, rfl⟩
      exact this _ (e.symm_apply_apply y)
    refine ⟨_, hy, ?_⟩
    rintro ⟨a, v⟩ h
    obtain rfl : e y = a := by
      have h' : Sends u ⟨a, v⟩ (e.symm a) := ⟨rfl, rfl⟩
      rw [h.unique h']
      exact e.apply_symm_apply a
    rfl
  exact isUniversalHom_of_cancel (isUniversalHom_repHom_std k H u hu)
    (isUniversalHom_repHom_std k H (u ≫ f) (hu.comp hf)) (repCell k H u f)

/-- The tensor functor chosen at a morphism with bijective fibres has universal coordinates. -/
theorem isUniversalHom_stdStrict {a b : Tagged.{w}} (M : a ⟶ b) (hM : IsFibreBijective M.hom) :
    IsUniversalHom (stdStrict k H M).1 :=
  isUniversalHom_of_iso
    (isUniversalHom_comp (isUniversalHom_stdTo k H a)
      (isUniversalHom_comp (isUniversalHom_repHom k H M.hom hM) (isUniversalHom_stdBack k H b)
        (𝟙 _)) (𝟙 _))
    (stdStrict k H M).2

end FactorizationHomology.Bridge

end
