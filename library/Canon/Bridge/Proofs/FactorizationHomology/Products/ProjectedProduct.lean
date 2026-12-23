/-
Functors of several variables read by projections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.SymMon

/-!
# Coordinates read by projections are universal

Let functors from the categories of a finite family to one category be jointly fully faithful and
let a functor of `n` variables of one kind have these variables as coordinates, read in that
category by an equivalence. Then the functor is, member by member, an equivalence and so universal;
followed by a morphism of families with universal coordinates it stays universal.

## Main results

* `FactorizationHomology.Bridge.isUniversal_idTests_of_isEquivalence`.
* `FactorizationHomology.Bridge.isEquivalence_of_projections`: the members are equivalences.
* `FactorizationHomology.Bridge.isUniversal_of_projections`.
* `FactorizationHomology.Bridge.IsUniversalHom.isUniversal_projected`.
-/

universe w

open CategoryTheory CategoryTheory.Limits PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {A B : Pr.{w, w, w+1} k}

/-- A cocontinuous linear equivalence is universal. -/
theorem isUniversal_idTests_of_isEquivalence (θ : A.carrier ⥤ B.carrier) [θ.IsEquivalence]
    (h : Canon.IsCocontinuousLinear k θ) : IsUniversal (idTests A) (idTests B) θ := by
  let e := θ.asEquivalence
  have : e.functor.Additive := h.additive
  have : e.functor.Linear k := h.linear
  have hinv : Canon.IsCocontinuousLinear k e.inverse :=
    ⟨inferInstance, e.inverseLinear k, inferInstance⟩
  exact IsUniversal.of_equivalence (t := idTests A) (t' := idTests B) e fun D G => by
    rw [isTested_id_iff, isTested_id_iff]
    exact ⟨fun hG => isCocontinuousLinear_comp h hG, fun hG =>
      isCocontinuousLinear_of_iso (e.invFunIdAssoc G) (isCocontinuousLinear_comp hinv hG)⟩

theorem conj_conj_eqToHom {C : Type*} [Category C] {p q r t : C} (h : p = q) (h' : r = t)
    (f : q ⟶ t) :
    eqToHom h.symm ≫ (eqToHom h ≫ f ≫ eqToHom h'.symm) ≫ eqToHom h' = f := by
  subst h h'
  simp

section Projections

variable {ι : Type} [DecidableEq ι] {V : ι → Pr.{w, w, w+1} k}
  (η : ∀ i, (V i).carrier ⥤ B.carrier)

/-- A factor of a fully faithful product of functors is faithful. -/
theorem faithful_of_faithful_pi [(Functor.pi η).Faithful] (i : ι) : (η i).Faithful where
  map_injective {a b f g} h := by
    let x : ∀ j, (V j).carrier := fun j => (nonempty_carrier (V j)).some
    have key : (single x i).map f = (single x i).map g := by
      refine (Functor.pi η).map_injective (funext fun j => ?_)
      by_cases hj : i = j
      · subst hj
        change (η i).map ((single x i ⋙ Pi.eval _ i).map f) =
          (η i).map ((single x i ⋙ Pi.eval _ i).map g)
        rw [Functor.congr_hom (single_comp_eval_self x i) f,
          Functor.congr_hom (single_comp_eval_self x i) g]
        simp [h]
      · change (η j).map ((single x i ⋙ Pi.eval _ j).map f) =
          (η j).map ((single x i ⋙ Pi.eval _ j).map g)
        rw [Functor.congr_hom (single_comp_eval_of_ne x hj) f,
          Functor.congr_hom (single_comp_eval_of_ne x hj) g]
        simp
    have hi : (single x i ⋙ Pi.eval _ i).map f = (single x i ⋙ Pi.eval _ i).map g :=
      congrFun key i
    rw [Functor.congr_hom (single_comp_eval_self x i) f,
      Functor.congr_hom (single_comp_eval_self x i) g] at hi
    exact (cancel_mono _).1 ((cancel_epi _).1 hi)

/-- A factor of a full product of functors is full. -/
theorem full_of_full_pi [(Functor.pi η).Full] (i : ι) : (η i).Full where
  map_surjective {a b} f := by
    let x : ∀ j, (V j).carrier := fun j => (nonempty_carrier (V j)).some
    let v : (Functor.pi η).obj ((single x i).obj a) ⟶ (Functor.pi η).obj ((single x i).obj b) :=
      fun j => if h : i = j then
          eqToHom (by subst h; exact congrArg (η i).obj (single_obj_self x i a)) ≫ f ≫
            eqToHom (by subst h; exact (congrArg (η i).obj (single_obj_self x i b)).symm)
        else eqToHom (congrArg (η j).obj
          ((single_obj_of_ne x h a).trans (single_obj_of_ne x h b).symm))
    refine ⟨eqToHom (single_obj_self x i a).symm ≫ (Functor.pi η).preimage v i ≫
      eqToHom (single_obj_self x i b), ?_⟩
    have hi : (η i).map ((Functor.pi η).preimage v i) = v i :=
      congrFun ((Functor.pi η).map_preimage v) i
    rw [Functor.map_comp, Functor.map_comp, hi]
    simp only [v, eqToHom_map, dif_pos]
    exact conj_conj_eqToHom (congrArg (η i).obj (single_obj_self x i a))
      (congrArg (η i).obj (single_obj_self x i b)) f

variable (one : A.carrier ⥤ B.carrier) [one.IsEquivalence]
  (T : (ι → A.carrier) ⥤ ∀ i, (V i).carrier)
  (e : ∀ i, T ⋙ Pi.eval _ i ⋙ η i ≅ Pi.eval (fun _ => A.carrier) i ⋙ one)

include T e in
/-- The functors reading the coordinates are equivalences. -/
theorem isEquivalence_of_projections [(Functor.pi η).Full] [(Functor.pi η).Faithful] (i : ι) :
    (η i).IsEquivalence :=
  have := faithful_of_faithful_pi η i
  have := full_of_full_pi η i
  have : (η i).EssSurj := ⟨fun b =>
    ⟨_, ⟨(e i).app (fun _ => one.objPreimage b) ≪≫ one.objObjPreimageIso b⟩⟩⟩
  { }

include e in
/-- Coordinates read by jointly fully faithful projections give a universal functor. -/
theorem isUniversal_of_projections [Finite ι] [(Functor.pi η).Full] [(Functor.pi η).Faithful]
    (hη : ∀ i, Canon.IsCocontinuousLinear k (η i)) (hone : Canon.IsCocontinuousLinear k one) :
    IsUniversal (piTests fun _ : ι => idTests A) (piTests fun i => idTests (V i)) T := by
  have := isEquivalence_of_projections η one T e
  let θ : ∀ i, A.carrier ⥤ (V i).carrier := fun i => one ⋙ (η i).inv
  have hθ : ∀ i, Canon.IsCocontinuousLinear k (θ i) := fun i => by
    let e' := (η i).asEquivalence
    have : e'.functor.Additive := (hη i).additive
    have : e'.functor.Linear k := (hη i).linear
    exact isCocontinuousLinear_comp hone
      (⟨inferInstanceAs e'.inverse.Additive, e'.inverseLinear k,
        inferInstanceAs (PreservesColimitsOfSize.{w, w} e'.inverse)⟩)
  refine (IsUniversal.pi fun i =>
    isUniversal_idTests_of_isEquivalence (θ i) (hθ i)).of_iso ?_
  exact (NatIso.pi' fun i =>
    (Functor.rightUnitor (T ⋙ Pi.eval _ i)).symm ≪≫
      Functor.isoWhiskerLeft (T ⋙ Pi.eval _ i) (η i).asEquivalence.unitIso ≪≫
        (Functor.associator (T ⋙ Pi.eval _ i) (η i) (η i).inv).symm ≪≫
          Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ e i) (η i).inv ≪≫
            Functor.associator _ _ _).symm

end Projections

/-- The functor of all variables of a morphism which keeps one member is the projection followed
by a cocontinuous linear functor. -/
theorem exists_multi_eq_eval {X : PrOp.Fam.{w} k} (p : X ⟶ PrOp.Fam.single B) (i : Fin X.1)
    (hp : ∀ j, Hom.index p j = if j = i then some 0 else none) :
    ∃ η : (X.2 i).carrier ⥤ B.carrier, Canon.IsCocontinuousLinear k η ∧
      Hom.multi p = Pi.eval (fun j => (X.2 j).carrier) i ⋙ η := by
  obtain ⟨G, hG, hpG⟩ := exists_coord p (funext hp) 0
  let i₀ : {j : Fin X.1 // (if j = i then some (0 : Fin 1) else none) = some 0} := ⟨i, if_pos rfl⟩
  have huniq : ∀ j : {j : Fin X.1 // (if j = i then some (0 : Fin 1) else none) = some 0},
      j = i₀ := fun j => Subtype.ext (by_contra fun h => by
      exact absurd ((if_neg h).symm.trans j.2) (by simp))
  let x : ∀ j : {j : Fin X.1 // (if j = i then some (0 : Fin 1) else none) = some 0},
      X.cat j.1 := fun j => (nonempty_carrier (X.2 j.1)).some
  have hcomap : Pi.comap (fun j => X.cat j) (Subtype.val :
      {j : Fin X.1 // (if j = i then some (0 : Fin 1) else none) = some 0} → Fin X.1) =
        Pi.eval (fun j => X.cat j) i ⋙ single x i₀ :=
    Functor.pi_ext _ _ fun j => by
      obtain rfl := huniq j
      exact (congrArg (Pi.eval (fun j => X.cat j) i ⋙ ·) (single_comp_eval_self x i₀)).symm
  obtain ⟨h₁, h₂, h₃⟩ := hG i₀ x
  refine ⟨single x i₀ ⋙ G, ⟨h₁, h₂, h₃⟩, hpG.trans ?_⟩
  rw [hcomap]
  rfl

/-- Coordinates read by projections, followed by universal coordinates, are universal. -/
theorem IsUniversalHom.isUniversal_projected {X : PrOp.Fam.{w} k} {P : Pr.{w, w, w+1} k}
    {f : X ⟶ PrOp.Fam.single P} (hf : IsUniversalHom f) (hi : ∀ i, Hom.index f i = some 0)
    (p : Fin X.1 → (X ⟶ PrOp.Fam.single B))
    (hp : ∀ i j, Hom.index (p i) j = if j = i then some 0 else none)
    (one : A.carrier ⥤ B.carrier) [one.IsEquivalence] (hone : Canon.IsCocontinuousLinear k one)
    (T : (Fin X.1 → A.carrier) ⥤ X.total)
    (e : ∀ i, T ⋙ Hom.multi (p i) ≅ Pi.eval (fun _ => A.carrier) i ⋙ one)
    (hff : (Functor.pi' fun i => Hom.multi (p i)).FullyFaithful) :
    IsUniversal (piTests fun _ : Fin X.1 => idTests A) (idTests P) (T ⋙ Hom.multi f) := by
  choose η hη hpη using fun i => exists_multi_eq_eval (p i) i (hp i)
  have hpi : (Functor.pi' fun i => Hom.multi (p i)) = Functor.pi η :=
    (congrArg Functor.pi' (funext hpη)).trans rfl
  have hff' : (Functor.pi η).FullyFaithful := hpi ▸ hff
  have := hff'.full
  have := hff'.faithful
  exact (isUniversal_of_projections η one T
    (fun i => eqToIso (congrArg (T ⋙ ·) (hpη i).symm) ≪≫ e i) hη hone).comp
      (hf.isUniversal_multi hi)

end FactorizationHomology.Bridge

end
