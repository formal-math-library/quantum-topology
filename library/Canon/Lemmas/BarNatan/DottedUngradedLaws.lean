/-
The operations of planar arc diagrams on formal complexes of dotted cobordisms without gradings.
-/
import Canon.Lemmas.BarNatan.DottedPlanarAssoc

/-!
# The operations of planar arc diagrams over `Cob³•/l` without gradings

The multilinear functor `BarNatan.ArcDiagram.dotCobLift` of a planar arc diagram places arbitrary
morphisms of `Cob³•/l`, homogeneous or not, into its holes.  It is additive in each hole, the
radial diagram acts as the identity and the composite of diagrams as the composite of the
functors, up to the renaming of loops.  So the induced operations on formal complexes satisfy the
unit and associativity laws up to isomorphism.

## Main results

* `BarNatan.Cob3Dotl.naturality_of_smul_homMk`: naturality between functors additive in each
  slot may be checked on multiples of classes of dotted cobordisms.
* `BarNatan.ArcDiagram.nonempty_dotCobLiftOp_radial_iso`,
  `BarNatan.ArcDiagram.nonempty_dotCobLiftOp_subst_iso`: the two laws.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable (R : Type) [CommRing R]

/-- Morphisms between the values of two functors on a product of the categories `Cob3Dotl`,
both additive in each slot, that are natural for the families of multiples of classes of dotted
cobordisms are natural for all families of morphisms. -/
theorem Cob3Dotl.naturality_of_smul_homMk {ι : Type} [Finite ι] [DecidableEq ι] {ks : ι → ℕ}
    {E : Type u} [Category.{v} E] [Preadditive E]
    {G G' : (∀ i, Cob3Dotl R (ks i)) ⥤ E} (hG : IsSlotAdditive G) (hG' : IsSlotAdditive G')
    (α : ∀ X : ∀ i, Cob3Dotl R (ks i), G.obj X ⟶ G'.obj X)
    (hα : ∀ (X Y : ∀ i, Cob3Dotl R (ks i)) (a : ι → R)
      (C : ∀ i, DottedCobordism (Cob3Dotl.smoothing R (X i)) (Cob3Dotl.smoothing R (Y i))),
      G.map (X := X) (Y := Y) (fun i => a i • Cob3Dotl.homMk R (C i)) ≫ α Y =
        α X ≫ G'.map (X := X) (Y := Y) (fun i => a i • Cob3Dotl.homMk R (C i)))
    {X Y : ∀ i, Cob3Dotl R (ks i)} (f : X ⟶ Y) : G.map f ≫ α Y = α X ≫ G'.map f := by
  have key : ∀ (S : Finset ι) (f : ∀ i, X i ⟶ Y i),
      (∀ i ∉ S, ∃ (a : R)
        (C : DottedCobordism (Cob3Dotl.smoothing R (X i)) (Cob3Dotl.smoothing R (Y i))),
        f i = a • Cob3Dotl.homMk R C) →
      G.map (f : X ⟶ Y) ≫ α Y = α X ≫ G'.map (f : X ⟶ Y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f hf
      choose a C hf using fun i => hf i (Finset.notMem_empty i)
      obtain rfl : f = fun i => a i • Cob3Dotl.homMk R (C i) := funext hf
      exact hα X Y a C
    | insert i₀ S hi₀ ih =>
      intro f hf
      have hmem : ∀ (a : R)
          (C : DottedCobordism (Cob3Dotl.smoothing R (X i₀)) (Cob3Dotl.smoothing R (Y i₀))),
          G.map (Function.update f i₀ (a • Cob3Dotl.homMk R C) : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ (a • Cob3Dotl.homMk R C) : X ⟶ Y) := by
        intro a C
        refine ih _ fun i hi => ?_
        by_cases h : i = i₀
        · subst h
          exact ⟨a, C, Function.update_self ..⟩
        · obtain ⟨a', C', hf'⟩ := hf i fun hmem => (Finset.mem_insert.1 hmem).elim h hi
          exact ⟨a', C', (Function.update_of_ne h _ _).trans hf'⟩
      have hzero : G.map (Function.update f i₀ 0 : X ⟶ Y) ≫ α Y =
          α X ≫ G'.map (Function.update f i₀ 0 : X ⟶ Y) := by
        rw [hG.map_update_zero, hG'.map_update_zero, Limits.zero_comp, Limits.comp_zero]
      have hadd : ∀ p q : X i₀ ⟶ Y i₀,
          G.map (Function.update f i₀ p : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ p : X ⟶ Y) →
          G.map (Function.update f i₀ q : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ q : X ⟶ Y) →
          G.map (Function.update f i₀ (p + q) : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ (p + q) : X ⟶ Y) := by
        intro p q hp hq
        rw [hG X Y f i₀, hG' X Y f i₀, Preadditive.add_comp, Preadditive.comp_add, hp, hq]
      have hupd : ∀ g : X i₀ ⟶ Y i₀, ∀ a : R,
          G.map (Function.update f i₀ (a • g) : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ (a • g) : X ⟶ Y) := by
        intro g
        refine Cob3Dotl.hom_induction R
          (O := Cob3Dotl.smoothing R (X i₀)) (O' := Cob3Dotl.smoothing R (Y i₀))
          (P := fun g => ∀ a : R, G.map (Function.update f i₀ (a • g) : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ (a • g) : X ⟶ Y))
          ?_ (fun C a => hmem a C) ?_ ?_ g
        · intro a
          have h0 : a • (0 : X i₀ ⟶ Y i₀) = 0 := smul_zero a
          exact (congrArg (fun g : X i₀ ⟶ Y i₀ =>
              G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
                α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y)) h0).mpr hzero
        · intro g₁ g₂ h₁ h₂ a
          have hsum : a • (g₁ + g₂ : X i₀ ⟶ Y i₀) = a • g₁ + a • g₂ := smul_add a g₁ g₂
          exact (congrArg (fun g : X i₀ ⟶ Y i₀ =>
              G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
                α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y)) hsum).mpr
            (hadd _ _ (h₁ a) (h₂ a))
        · intro b g₁ h₁ a
          have hsmul : a • (b • g₁ : X i₀ ⟶ Y i₀) = (a * b) • g₁ := (mul_smul a b g₁).symm
          exact (congrArg (fun g : X i₀ ⟶ Y i₀ =>
              G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
                α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y)) hsmul).mpr (h₁ (a * b))
      have h := hupd (f i₀) 1
      rwa [one_smul, Function.update_eq_self] at h
  cases nonempty_fintype ι
  exact key Finset.univ f fun i hi => absurd (Finset.mem_univ i) hi

namespace ArcDiagram

variable {k : ℕ}

/-- The operation of a planar arc diagram on the morphisms of `Cob³•/l` is additive in each
hole. -/
theorem isSlotAdditive_dotCobLift {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) : IsSlotAdditive (D.dotCobLift R hD) :=
  isSlotAdditive_multiLiftLin R (fun i => dottedRel R (ks i)) (D.dotCobQuot R hD)
    (D.killsRelLin_dotCobQuot R hD)

/-- **The radial diagram acts as the identity on formal complexes over `Cob³•/l`**, up to
isomorphism of complexes. -/
theorem nonempty_dotCobLiftOp_radial_iso (h : (radial k).IsDrawable)
    (Ω : Kom (Mat_ (Cob3Dotl R k))) :
    Nonempty (complexOperation ((radial k).dotCobLift R h) (fun _ => Ω) ≅ Ω) := by
  let e : (radial k).dotCobLift R h ≅ Pi.eval (fun _ : Fin 1 => Cob3Dotl R k) default :=
    NatIso.ofComponents
      (fun X => eqToIso (congrArg ((radial k).dotCobLift R h).obj
          (funext fun i => congrArg X (Subsingleton.elim i default) :
            X = fun _ => X default)) ≪≫
        (ShiftedDotted.forget R k).mapIso
          (ShiftedDotted.isoOfIso R (radialIso (Cob3Dotl.smoothing R (X default)))
            (rfl : (0 : ℤ) = 0)))
      (by
        intro X Y f
        obtain ⟨X₀, rfl⟩ : ∃ X₀, X = fun _ => X₀ :=
          ⟨X default, funext fun i => congrArg X (Subsingleton.elim i default)⟩
        obtain ⟨Y₀, rfl⟩ : ∃ Y₀, Y = fun _ => Y₀ :=
          ⟨Y default, funext fun i => congrArg Y (Subsingleton.elim i default)⟩
        obtain ⟨f₀, rfl⟩ : ∃ f₀ : X₀ ⟶ Y₀, f = fun _ => f₀ :=
          ⟨f default, funext fun i => by obtain rfl := Subsingleton.elim i default; rfl⟩
        change ((radial k).dotCobLift R h).map (X := fun _ => X₀) (Y := fun _ => Y₀)
            (fun _ => f₀) ≫ (𝟙 _ ≫ Cob3Dotl.homMk R _) =
          (𝟙 _ ≫ Cob3Dotl.homMk R _) ≫ f₀
        refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
          (congrArg (· ≫ f₀) (Category.id_comp _)).symm)
        refine (congrArg (· ≫ _) (dotlMap_eq_dotCobLift_map R (radial k) h (X := fun _ => X₀)
          (Y := fun _ => Y₀) (fun _ => f₀)).symm).trans ?_
        exact dotlMap_radial_comp R h f₀)
  exact ⟨complexOperationCongr (isSlotAdditive_dotCobLift R (radial k) h) isSlotAdditive_eval e
    (fun _ => Ω) ≪≫ complexOperationUnitIso Ω⟩

section Subst

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} {κ : ι → Type}
  [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι']

/-- The functor of a planar arc diagram `D` composed with the functors of planar arc diagrams
`E i` placed into its holes is naturally isomorphic to that of the diagram `D.subst E` with its
holes renamed along a bijection `e`, on all morphisms of `Cob³•/l`. -/
noncomputable def dotCobLiftSubstIso (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ((D.subst E).reindex e).IsDrawable) :
    sigmaComp (C := fun x : Σ i, κ i => Cob3Dotl R (ls x.1 x.2)) (Equiv.refl _)
        (fun i => (E i).dotCobLift R (hE i)) (D.dotCobLift R hD) ≅
      slotComp (C := fun x : Σ i, κ i => Cob3Dotl R (ls x.1 x.2)) e.symm
        (((D.subst E).reindex e).dotCobLift R h) :=
  NatIso.ofComponents
    (fun X => (ShiftedDotted.forget R k).mapIso
        (ShiftedDotted.isoOfIso R (ArcDiagram.nestIso D E (fun i => (hE i).smoothing_pair)
          hD.smoothing_pair (hD.subst hE).smoothing_pair fun x => Cob3Dotl.smoothing R (X x))
          (rfl : (0 : ℤ) = 0)) ≪≫
      (ShiftedDotted.forget R k).mapIso
        (ShiftedDotted.isoOfIso R (ArcDiagram.reindexIso e (D.subst E)
          fun x => Cob3Dotl.smoothing R (X x)).symm (rfl : (0 : ℤ) = 0)))
    (by
      intro X Y f
      let lo : LinearOrder (Σ i, κ i) :=
        sigmaLexOrder fun i => (inferInstance : LinearOrder (κ i))
      refine Cob3Dotl.naturality_of_smul_homMk R
        (G := sigmaComp (C := fun x : Σ i, κ i => Cob3Dotl R (ls x.1 x.2)) (Equiv.refl _)
          (fun i => (E i).dotCobLift R (hE i)) (D.dotCobLift R hD))
        (G' := slotComp (C := fun x : Σ i, κ i => Cob3Dotl R (ls x.1 x.2)) e.symm
          (((D.subst E).reindex e).dotCobLift R h))
        (isSlotAdditive_sigmaComp (Equiv.refl _)
          (fun i => isSlotAdditive_dotCobLift R (E i) (hE i))
          (isSlotAdditive_dotCobLift R D hD))
        (isSlotAdditive_slotComp e.symm (isSlotAdditive_dotCobLift R _ h))
        (fun Z => ((ShiftedDotted.forget R k).mapIso
            (ShiftedDotted.isoOfIso R (ArcDiagram.nestIso D E (fun i => (hE i).smoothing_pair)
              hD.smoothing_pair (hD.subst hE).smoothing_pair fun x => Cob3Dotl.smoothing R (Z x))
              (rfl : (0 : ℤ) = 0)) ≪≫
          (ShiftedDotted.forget R k).mapIso
            (ShiftedDotted.isoOfIso R (ArcDiagram.reindexIso e (D.subst E)
              fun x => Cob3Dotl.smoothing R (Z x)).symm (rfl : (0 : ℤ) = 0))).hom) ?_ f
      intro X Y a C
      change (D.dotCobLift R hD).map
          (X := fun i => Cob3Dotl.of R ((E i).smoothing fun j => Cob3Dotl.smoothing R (X ⟨i, j⟩)))
          (Y := fun i => Cob3Dotl.of R ((E i).smoothing fun j => Cob3Dotl.smoothing R (Y ⟨i, j⟩)))
          (fun i => ((E i).dotCobLift R (hE i)).map
            (X := fun j => X ⟨i, j⟩) (Y := fun j => Y ⟨i, j⟩)
            (fun j => a ⟨i, j⟩ • Cob3Dotl.homMk R (C ⟨i, j⟩))) ≫
          (Cob3Dotl.homMk R _ ≫ Cob3Dotl.homMk R _) =
        (Cob3Dotl.homMk R _ ≫ Cob3Dotl.homMk R _) ≫
          (((D.subst E).reindex e).dotCobLift R h).map
            (X := fun c => X (e.symm c)) (Y := fun c => Y (e.symm c))
            (fun c => a (e.symm c) • Cob3Dotl.homMk R (C (e.symm c)))
      have hin : (fun i => (E i).dotlMap R (hE i)
          (X := fun j => Cob3Dotl.of R (Cob3Dotl.smoothing R (X ⟨i, j⟩)))
          (Y := fun j => Cob3Dotl.of R (Cob3Dotl.smoothing R (Y ⟨i, j⟩)))
          (fun j => a ⟨i, j⟩ • Cob3Dotl.homMk R (C ⟨i, j⟩))) =
        fun i => ((E i).dotCobLift R (hE i)).map (X := fun j => X ⟨i, j⟩) (Y := fun j => Y ⟨i, j⟩)
          (fun j => a ⟨i, j⟩ • Cob3Dotl.homMk R (C ⟨i, j⟩)) :=
        funext fun i => dotlMap_eq_dotCobLift_map R (E i) (hE i) _
      refine (congrArg (· ≫ _) ((congrArg (D.dotlMap R hD
        (X := fun i => Cob3Dotl.of R ((E i).smoothing fun j => Cob3Dotl.smoothing R (X ⟨i, j⟩)))
        (Y := fun i => Cob3Dotl.of R ((E i).smoothing fun j => Cob3Dotl.smoothing R (Y ⟨i, j⟩))))
        hin).trans (dotlMap_eq_dotCobLift_map R D hD _)).symm).trans ?_
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (dotlMap_eq_dotCobLift_map R _ h _))
      exact dotlMap_dotlMap_smul_homMk_comp R D E hD hE e h a C)

end Subst

/-- **The operations of planar arc diagrams on formal complexes over `Cob³•/l` are
associative**, up to isomorphism of complexes. -/
theorem nonempty_dotCobLiftOp_subst_iso {d : ℕ} {ks : Fin d → ℕ} {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (Fin (n i)) (ls i) (ks i))
    (hE : ∀ i, (E i).IsDrawable) (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable)
    (Ω : ∀ i j, Kom (Mat_ (Cob3Dotl R (ls i j)))) :
    Nonempty (complexOperation (((D.subst E).reindex finSigmaFinEquiv).dotCobLift R h)
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      complexOperation (D.dotCobLift R hD)
        fun i => complexOperation ((E i).dotCobLift R (hE i)) (Ω i)) := by
  let lo : LinearOrder (Σ i, Fin (n i)) :=
    sigmaLexOrder fun i => (inferInstance : LinearOrder (Fin (n i)))
  have hG := isSlotAdditive_dotCobLift R D hD
  have hF := fun i => isSlotAdditive_dotCobLift R (E i) (hE i)
  have hH := isSlotAdditive_dotCobLift R _ h
  have i1 := complexOperationSlotIso finSigmaFinEquiv.symm
      (sigmaLexOrder_symm_lt finSigmaFinEquiv
        (fun i i' j j' hi => finSigmaFinEquiv_lt_of_fst_lt i i' j j' hi)
        (fun i j j' hj => finSigmaFinEquiv_lt_of_snd_lt i j j' hj)) hH
      (fun x : Σ i, Fin (n i) => Ω x.1 x.2)
  have i2 := complexOperationCongr (isSlotAdditive_slotComp finSigmaFinEquiv.symm hH)
      (isSlotAdditive_sigmaComp (Equiv.refl _) hF hG)
      (dotCobLiftSubstIso R D E hD hE finSigmaFinEquiv h).symm (fun x => Ω x.1 x.2)
  have i3 := complexOperationSigmaIso (C := fun x : Σ i, Fin (n i) => Cob3Dotl R (ls x.1 x.2))
      (D := fun i => Cob3Dotl R (ks i)) (E := Cob3Dotl R k)
      (F := fun i => (E i).dotCobLift R (hE i)) (G := D.dotCobLift R hD)
      (Equiv.refl _) (fun i i' j j' h => sigmaLexOrder_lt_of_lt
        (fun i => (inferInstance : LinearOrder (Fin (n i)))) i i' j j' h)
      (fun i j j' h => (sigmaLexOrder_lt_iff
        (fun i => (inferInstance : LinearOrder (Fin (n i)))) i j j').2 h) hF hG
      (fun x => Ω x.1 x.2)
  exact ⟨i1.symm ≪≫ i2 ≪≫ i3⟩

end ArcDiagram

end BarNatan
