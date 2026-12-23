import Canon.CategoryTheory.Omega.Cell.StrictDisk
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Coproduct
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.TransfiniteCompositionOfShape

/-!
# The skeleta of a strict ω-category

The cells of dimension less than `k` of a strict ω-category `X` form a strict ω-category, its `k`-th
skeleton. The skeleta start with the initial object, and `X` is their colimit.

## Main definitions

* `ComplementaryLemmas.OmegaCat.sub`: the strict ω-category on a set of cells that is closed under sources,
  targets and composites.
* `ComplementaryLemmas.OmegaCat.skel`, `ComplementaryLemmas.OmegaCat.skelFunctor`: the skeleta.
* `ComplementaryLemmas.OmegaCat.skelComposition`: the colimit of the skeleta, as a transfinite composition.
-/

universe u

open CategoryTheory Limits

namespace ComplementaryLemmas.OmegaCat

variable {X Y : OmegaCat.{u}}

/-- A set of cells that contains the sources, targets and composites of its members. -/
structure IsClosedUnder (X : OmegaCat.{u}) (D : Set X.carrier) : Prop where
  src_mem (j : ℕ) {a : X.carrier} : a ∈ D → X.str.src j a ∈ D
  tgt_mem (j : ℕ) {a : X.carrier} : a ∈ D → X.str.tgt j a ∈ D
  comp_mem {j : ℕ} {a b : X.carrier} : a ∈ D → b ∈ D → X.str.tgt j a = X.str.src j b →
    X.str.comp j a b ∈ D

variable {D : Set X.carrier}

open scoped Classical in
/-- Composites in a part of a strict ω-category. -/
noncomputable def subComp (hD : IsClosedUnder X D) (j : ℕ) (a b : D) : D :=
  if h : X.str.tgt j a.1 = X.str.src j b.1 then ⟨_, hD.comp_mem a.2 b.2 h⟩ else a

/-- The composite in a part of a strict ω-category of two cells that meet. -/
theorem subComp_val (hD : IsClosedUnder X D) {j : ℕ} {a b : D}
    (h : X.str.tgt j a.1 = X.str.src j b.1) :
    (subComp hD j a b).1 = X.str.comp j a.1 b.1 := by
  rw [subComp, dif_pos h]

/-- The strict ω-category on a set of cells that is closed under sources, targets and
composites. -/
noncomputable def sub (hD : IsClosedUnder X D) : OmegaCat.{u} :=
  ⟨D, .of
      (src := fun j a => ⟨_, hD.src_mem j a.2⟩)
      (tgt := fun j a => ⟨_, hD.tgt_mem j a.2⟩)
      (comp := subComp hD)
      (exists_dim := fun a => by
        obtain ⟨j, hj⟩ := X.str.exists_dim a.1
        exact ⟨j, Subtype.ext hj⟩)
      (bdry_low := fun i j a h => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := X.str.bdry_low i j a.1 h
        exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄⟩)
      (bdry_high := fun i j a h => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := X.str.bdry_high i j a.1 h
        exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄⟩)
      (bdry_comp := fun j a b h => by
        have e := congrArg Subtype.val h
        obtain ⟨h₁, h₂⟩ := X.str.bdry_comp j a.1 b.1 e
        exact ⟨Subtype.ext ((congrArg _ (subComp_val hD e)).trans h₁),
          Subtype.ext ((congrArg _ (subComp_val hD e)).trans h₂)⟩)
      (bdry_comp_high := fun i j a b hij h => by
        have e := congrArg Subtype.val h
        obtain ⟨h₁, h₂⟩ := X.str.bdry_comp_high i j a.1 b.1 hij e
        have e₁ : X.str.tgt j (X.str.src i a.1) = X.str.src j (X.str.src i b.1) :=
          (X.str.tgt_src_of_lt hij _).trans (e.trans (X.str.src_src_of_lt hij _).symm)
        have e₂ : X.str.tgt j (X.str.tgt i a.1) = X.str.src j (X.str.tgt i b.1) :=
          (X.str.tgt_tgt_of_lt hij _).trans (e.trans (X.str.src_tgt_of_lt hij _).symm)
        exact ⟨Subtype.ext (((congrArg _ (subComp_val hD e)).trans h₁).trans
          (subComp_val hD (a := ⟨_, hD.src_mem i a.2⟩) (b := ⟨_, hD.src_mem i b.2⟩) e₁).symm),
          Subtype.ext (((congrArg _ (subComp_val hD e)).trans h₂).trans
            (subComp_val hD (a := ⟨_, hD.tgt_mem i a.2⟩) (b := ⟨_, hD.tgt_mem i b.2⟩) e₂).symm)⟩)
      (id_comp := fun j a => Subtype.ext
        ((subComp_val hD (X.str.tgt_src_of_le (Nat.le_refl j) _)).trans (X.str.id_comp j a.1)))
      (comp_id := fun j a => Subtype.ext
        ((subComp_val hD (X.str.src_tgt_of_le (Nat.le_refl j) _).symm).trans (X.str.comp_id j a.1)))
      (assoc := fun j a b c h h' => by
        have e := congrArg Subtype.val h
        have e' := congrArg Subtype.val h'
        refine Subtype.ext ((subComp_val hD ?_).trans (Eq.trans ?_ (subComp_val hD ?_).symm))
        · rw [subComp_val hD e, (X.str.bdry_comp _ _ _ e).2]
          exact e'
        · rw [subComp_val hD e, subComp_val hD e']
          exact X.str.assoc j _ _ _ e e'
        · rw [subComp_val hD e', (X.str.bdry_comp _ _ _ e').1]
          exact e)
      (interchange := fun i j a b c d hij h h' h'' => by
        have e : X.str.tgt j a.1 = X.str.src j b.1 := congrArg Subtype.val h
        have e' : X.str.tgt j c.1 = X.str.src j d.1 := congrArg Subtype.val h'
        have e'' : X.str.tgt i a.1 = X.str.src i c.1 := congrArg Subtype.val h''
        have hbd : X.str.tgt i b.1 = X.str.src i d.1 := by
          rw [← X.str.tgt_src_of_lt hij, ← e, X.str.tgt_tgt_of_lt hij, e'',
            ← X.str.src_tgt_of_lt hij c.1, e', X.str.src_src_of_lt hij]
        refine Subtype.ext ((subComp_val hD ?_).trans (Eq.trans ?_ (subComp_val hD ?_).symm))
        · rw [subComp_val hD e, subComp_val hD e', ← X.str.tgt_tgt_of_lt hij,
            (X.str.bdry_comp _ _ _ e).2, ← X.str.src_src_of_lt hij (X.str.comp _ _ _),
            (X.str.bdry_comp _ _ _ e').1, X.str.tgt_tgt_of_lt hij, X.str.src_src_of_lt hij, hbd,
            ← X.str.src_tgt_of_lt hij c.1, e', X.str.src_src_of_lt hij]
        · rw [subComp_val hD e, subComp_val hD e', subComp_val hD e'', subComp_val hD hbd]
          exact X.str.interchange i j _ _ _ _ hij e e' e''
        · rw [subComp_val hD e'', subComp_val hD hbd, (X.str.bdry_comp_high _ _ _ _ hij e'').2,
            (X.str.bdry_comp_high _ _ _ _ hij hbd).1, e, e'])⟩

/-- The inclusion of a part of a strict ω-category. -/
noncomputable def subIncl (hD : IsClosedUnder X D) : sub hD ⟶ X :=
  Hom.of
    (toFun := Subtype.val)
    (map_src := fun _ _ => rfl)
    (map_tgt := fun _ _ => rfl)
    (map_comp := fun _ _ _ h => subComp_val hD (congrArg Subtype.val h))

/-- A strict ω-functor with values in a part of its target, as a functor to that part. -/
noncomputable def subLift (hD : IsClosedUnder X D) (F : Y ⟶ X) (hF : ∀ a, F.toFun a ∈ D) :
    Y ⟶ sub hD :=
  Hom.of
    (toFun := fun a => ⟨F.toFun a, hF a⟩)
    (map_src := fun j a => Subtype.ext (F.map_src j a))
    (map_tgt := fun j a => Subtype.ext (F.map_tgt j a))
    (map_comp := fun j a b h => Subtype.ext ((F.map_comp j a b h).trans
      (subComp_val hD (a := ⟨_, hF a⟩) (b := ⟨_, hF b⟩)
        ((F.map_tgt j a).symm.trans ((congrArg F.toFun h).trans (F.map_src j b)))).symm))

/-- The cells of dimension less than `k`. -/
def below (X : OmegaCat.{u}) (k : ℕ) : Set X.carrier := {a | ∃ i < k, X.str.src i a = a}

/-- The cells of dimension less than `k` are closed under sources, targets and composites. -/
theorem isClosedUnder_below (X : OmegaCat.{u}) (k : ℕ) : IsClosedUnder X (below X k) where
  src_mem j a := by
    rintro ⟨i, hi, ha⟩
    refine ⟨i, hi, ?_⟩
    obtain h | h := Nat.lt_or_ge i j
    · rw [X.str.src_eq_of_le h.le ha, ha]
    · exact X.str.src_src_of_le h a
  tgt_mem j a := by
    rintro ⟨i, hi, ha⟩
    refine ⟨i, hi, ?_⟩
    obtain h | h := Nat.lt_or_ge i j
    · rw [X.str.tgt_eq_of_le h.le ha, ha]
    · exact X.str.src_tgt_of_le h a
  comp_mem {j a b} := by
    rintro ⟨i, hi, ha⟩ ⟨i', hi', hb⟩ h
    have ha' := X.str.src_eq_of_le (Nat.le_max_left i i') ha
    have hb' := X.str.src_eq_of_le (Nat.le_max_right i i') hb
    refine ⟨max i i', Nat.max_lt.2 ⟨hi, hi'⟩, ?_⟩
    obtain h' | h' := Nat.lt_or_ge j (max i i')
    · rw [(X.str.bdry_comp_high _ _ _ _ h' h).1, ha', hb']
    · rw [X.str.tgt_eq_of_le h' ha', X.str.src_eq_of_le h' hb'] at h
      rw [h, X.str.comp_self (X.str.src_eq_of_le h' hb'), hb']

/-- The skeleton of the cells of dimension less than `k`. -/
noncomputable def skel (X : OmegaCat.{u}) (k : ℕ) : OmegaCat.{u} := sub (isClosedUnder_below X k)

/-- The inclusion of a skeleton. -/
noncomputable def skelVal (X : OmegaCat.{u}) (k : ℕ) : skel X k ⟶ X := subIncl _

/-- The inclusion of a skeleton is injective on cells. -/
theorem skelVal_injective (X : OmegaCat.{u}) (k : ℕ) : Function.Injective (skelVal X k).toFun :=
  Subtype.val_injective

/-- The inclusion of a skeleton in a larger one. -/
noncomputable def skelMap (X : OmegaCat.{u}) {k l : ℕ} (h : k ≤ l) : skel X k ⟶ skel X l :=
  subLift _ (subIncl _) fun a => by
    obtain ⟨i, hi, ha⟩ := a.2
    exact ⟨i, hi.trans_le h, ha⟩

/-- The skeleta of a strict ω-category and their inclusions. -/
noncomputable def skelFunctor (X : OmegaCat.{u}) : ℕ ⥤ OmegaCat.{u} where
  obj := skel X
  map f := skelMap X (leOfHom f)
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

/-- There are no cells of negative dimension. -/
instance (X : OmegaCat.{u}) : IsEmpty (skel X 0).carrier :=
  ⟨fun ⟨_, _, h, _⟩ => Nat.not_lt_zero _ h⟩

/-- The inclusions of the skeleta. -/
noncomputable def skelIncl (X : OmegaCat.{u}) : skelFunctor X ⟶ (Functor.const ℕ).obj X where
  app := skelVal X
  naturality _ _ _ := hom_ext fun _ => rfl

/-- A member of a compatible family of strict ω-functors from the skeleta. -/
abbrev skelApp (s : Cocone (skelFunctor X)) (k : ℕ) : skel X k ⟶ s.pt := s.ι.app k

/-- Every cell lies in a skeleton. -/
theorem exists_mem_below (a : X.carrier) : ∃ k, a ∈ below X k := by
  obtain ⟨j, hj⟩ := X.str.exists_dim a
  exact ⟨j + 1, j, j.lt_succ_self, hj⟩

/-- The values on a cell of a compatible family of strict ω-functors from the skeleta. -/
theorem skel_app_eq (s : Cocone (skelFunctor X)) {k l : ℕ} (a : X.carrier) (hk : a ∈ below X k)
    (hl : a ∈ below X l) : (skelApp s k).toFun ⟨a, hk⟩ = (skelApp s l).toFun ⟨a, hl⟩ := by
  wlog h : k ≤ l generalizing k l
  · exact (this hl hk (Nat.le_of_not_ge h)).symm
  · have e : skelMap X h ≫ skelApp s l = skelApp s k := s.w (homOfLE h)
    exact congrArg (fun F : skel X k ⟶ s.pt => F.toFun ⟨a, hk⟩) e.symm

/-- A strict ω-category is the colimit of its skeleta. -/
noncomputable def isColimitSkel (X : OmegaCat.{u}) : IsColimit (Cocone.mk X (skelIncl X)) where
  desc s :=
    Hom.of
      (toFun := fun a => (skelApp s (exists_mem_below a).choose).toFun
        ⟨a, (exists_mem_below a).choose_spec⟩)
      (map_src := fun j a => (skel_app_eq s _ _ ((isClosedUnder_below X _).src_mem j
        (exists_mem_below a).choose_spec)).trans
          ((skelApp s _).map_src j ⟨a, (exists_mem_below a).choose_spec⟩))
      (map_tgt := fun j a => (skel_app_eq s _ _ ((isClosedUnder_below X _).tgt_mem j
        (exists_mem_below a).choose_spec)).trans
          ((skelApp s _).map_tgt j ⟨a, (exists_mem_below a).choose_spec⟩))
      (map_comp := fun j a b h => by
        obtain ⟨k, hk⟩ := exists_mem_below a
        obtain ⟨l, hl⟩ := exists_mem_below b
        have hk' : a ∈ below X (max k l) := by
          obtain ⟨i, hi, ha⟩ := hk
          exact ⟨i, hi.trans_le (Nat.le_max_left k l), ha⟩
        have hl' : b ∈ below X (max k l) := by
          obtain ⟨i, hi, hb⟩ := hl
          exact ⟨i, hi.trans_le (Nat.le_max_right k l), hb⟩
        rw [skel_app_eq s a _ hk', skel_app_eq s b _ hl',
          skel_app_eq s _ _ ((isClosedUnder_below X (max k l)).comp_mem hk' hl' h),
          ← (skelApp s (max k l)).map_comp j ⟨a, hk'⟩ ⟨b, hl'⟩ (Subtype.ext h)]
        exact congrArg _ (Subtype.ext (subComp_val (isClosedUnder_below X (max k l))
          (a := ⟨a, hk'⟩) (b := ⟨b, hl'⟩) h).symm))
  fac s k := hom_ext fun a : below X k => skel_app_eq s a.1 _ a.2
  uniq s m hm := hom_ext fun a =>
    congrArg (fun F : skel X (exists_mem_below a).choose ⟶ s.pt =>
      F.toFun ⟨a, (exists_mem_below a).choose_spec⟩) (hm (exists_mem_below a).choose)

/-- A strict ω-category is the composition of the sequence of its skeleta. -/
noncomputable def skelComposition (X : OmegaCat.{u}) :
    TransfiniteCompositionOfShape ℕ (initial.to X) where
  F := skelFunctor X
  isoBot := IsInitial.uniqueUpToIso (isInitialOfIsEmpty (skel X 0)) initialIsInitial
  incl := skelIncl X
  isColimit := isColimitSkel X
  fac := initialIsInitial.hom_ext _ _

end ComplementaryLemmas.OmegaCat
