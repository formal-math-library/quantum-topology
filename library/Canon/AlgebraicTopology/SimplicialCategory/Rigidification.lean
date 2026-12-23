import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Presheaf


universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

namespace SSet

structure Rigidification (X : SSet.{u}) where
  carrier : Type u
  [category : Category.{u} carrier]
  [simplicialCategory : SimplicialCategory carrier]
  unit : X ⟶ SimplicialNerve carrier
  desc {E : Type u} [Category.{u} E] [SimplicialCategory E] (φ : X ⟶ SimplicialNerve E) :
    EnrichedFunctor SSet.{u} carrier E
  fac {E : Type u} [Category.{u} E] [SimplicialCategory E] (φ : X ⟶ SimplicialNerve E)
    (n : SimplexCategoryᵒᵖ) (σ : X.obj n) :
    EnrichedFunctor.comp SSet.{u} (unit.app n σ) (desc φ) = φ.app n σ
  uniq {E : Type u} [Category.{u} E] [SimplicialCategory E] (φ : X ⟶ SimplicialNerve E)
    (F : EnrichedFunctor SSet.{u} carrier E)
    (hF : ∀ n σ, EnrichedFunctor.comp SSet.{u} (unit.app n σ) F = φ.app n σ) : F = desc φ

attribute [instance] Rigidification.category Rigidification.simplicialCategory

def Rigidification.obj {X : SSet.{u}} (R : Rigidification X) (x : X _⦋0⦌) : R.carrier :=
  EnrichedFunctor.obj (R.unit.app (op ⦋0⦌) x) (SimplicialThickening.mk (ULift.up 0))

def Rigidification.map {X Y : SSet.{u}} (f : X ⟶ Y) (R : Rigidification X)
    (S : Rigidification Y) : EnrichedFunctor SSet.{u} R.carrier S.carrier :=
  R.desc (f ≫ S.unit)

/-- The factorisation law of `stdSimplexRigidification`: a map `φ` from `Δ[n]` to a coherent nerve
is, on every simplex of `Δ[n]`, the simplex of the thickening of `[n]` followed by the simplicial
functor `yonedaEquiv φ`. -/
theorem stdSimplexRigidification_fac (n : ℕ) {E : Type u} [Category.{u} E] [SimplicialCategory E]
    (φ : (Δ[n] : SSet.{u}) ⟶ SimplicialNerve E) (m : SimplexCategoryᵒᵖ)
    (σ : (Δ[n] : SSet.{u}).obj m) :
    EnrichedFunctor.comp SSet.{u}
      ((yonedaEquiv.symm (EnrichedFunctor.id SSet.{u} _) :
        (Δ[n] : SSet.{u}) ⟶ SimplicialNerve (SimplicialThickening (ULift.{u} (Fin (n + 1))))).app
          m σ) (yonedaEquiv φ) =
      φ.app m σ := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
  conv_rhs => rw [← yonedaEquiv.symm_apply_apply φ]
  rfl

/-- The uniqueness law of `stdSimplexRigidification`: a simplicial functor `F` out of the
thickening of `[n]` that restricts, along every simplex of `Δ[n]`, to the value of `φ` on that
simplex is `yonedaEquiv φ`: it is its own restriction along the top simplex. -/
theorem stdSimplexRigidification_uniq (n : ℕ) {E : Type u} [Category.{u} E] [SimplicialCategory E]
    (φ : (Δ[n] : SSet.{u}) ⟶ SimplicialNerve E)
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) E)
    (hF : ∀ m σ, EnrichedFunctor.comp SSet.{u}
      ((yonedaEquiv.symm (EnrichedFunctor.id SSet.{u} _) :
        (Δ[n] : SSet.{u}) ⟶ SimplicialNerve (SimplicialThickening (ULift.{u} (Fin (n + 1))))).app
          m σ) F = φ.app m σ) :
    F = yonedaEquiv φ := by
  refine Eq.trans ?_ (hF (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 _)))
  show F = EnrichedFunctor.comp SSet (EnrichedFunctor.comp SSet
    (SimplicialThickening.functor OrderHom.id) (EnrichedFunctor.id SSet _)) F
  rw [SimplicialThickening.functor_id]
  rfl

noncomputable def stdSimplexRigidification (n : ℕ) : Rigidification (Δ[n] : SSet.{u}) where
  carrier := SimplicialThickening (ULift.{u} (Fin (n + 1)))
  unit := yonedaEquiv.symm (EnrichedFunctor.id SSet.{u} _)
  desc φ := yonedaEquiv φ
  fac := stdSimplexRigidification_fac n
  uniq := stdSimplexRigidification_uniq n

/-- The factorisation law of `Rigidification.ofIso`: a map `φ` from `X` to a coherent nerve is,
on every simplex of `X`, the unit of `S` after `e.hom` followed by the simplicial functor that `S`
induces from `e.inv ≫ φ`. -/
theorem Rigidification.ofIso_fac {X Y : SSet.{u}} (e : X ≅ Y) (S : Rigidification Y) {E : Type u}
    [Category.{u} E] [SimplicialCategory E] (φ : X ⟶ SimplicialNerve E) (n : SimplexCategoryᵒᵖ)
    (σ : X.obj n) :
    EnrichedFunctor.comp SSet.{u} ((e.hom ≫ S.unit).app n σ) (S.desc (e.inv ≫ φ)) = φ.app n σ :=
  (S.fac (e.inv ≫ φ) n (e.hom.app n σ)).trans
    (congrArg (fun τ ↦ φ.app n τ) (congrArg (fun f : X ⟶ X ↦ f.app n σ) e.hom_inv_id))

/-- The uniqueness law of `Rigidification.ofIso`: a simplicial functor `F` out of the carrier of
`S` that restricts, along the unit of `S` after `e.hom`, to `φ` is the functor that `S` induces
from `e.inv ≫ φ`. -/
theorem Rigidification.ofIso_uniq {X Y : SSet.{u}} (e : X ≅ Y) (S : Rigidification Y)
    {E : Type u} [Category.{u} E] [SimplicialCategory E] (φ : X ⟶ SimplicialNerve E)
    (F : EnrichedFunctor SSet.{u} S.carrier E)
    (hF : ∀ n σ, EnrichedFunctor.comp SSet.{u} ((e.hom ≫ S.unit).app n σ) F = φ.app n σ) :
    F = S.desc (e.inv ≫ φ) :=
  S.uniq _ F fun n τ ↦
    (congrArg (fun τ' ↦ EnrichedFunctor.comp SSet.{u} (S.unit.app n τ') F)
      (congrArg (fun f : Y ⟶ Y ↦ f.app n τ) e.inv_hom_id)).symm.trans (hF n (e.inv.app n τ))

noncomputable def Rigidification.ofIso {X Y : SSet.{u}} (e : X ≅ Y) (S : Rigidification Y) :
    Rigidification X where
  carrier := S.carrier
  unit := e.hom ≫ S.unit
  desc φ := S.desc (e.inv ≫ φ)
  fac := Rigidification.ofIso_fac e S
  uniq := Rigidification.ofIso_uniq e S

structure Necklace where
  N : ℕ
  joins : Finset (Fin (N + 1))
  zero_mem : 0 ∈ joins
  last_mem : Fin.last N ∈ joins

namespace Necklace

variable (T : Necklace)

def toSubcomplex : (Δ[T.N] : SSet.{u}).Subcomplex where
  obj _ := {σ | ∀ c ∈ T.joins, ∀ p q,
    ¬ (stdSimplex.asOrderHom σ p < c ∧ c < stdSimplex.asOrderHom σ q)}
  map i _ hσ c hc p q := hσ c hc (i.unop.toOrderHom p) (i.unop.toOrderHom q)

def vertex (k : Fin (T.N + 1)) : (T.toSubcomplex : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.const _ k _, fun _ _ _ _ h ↦ lt_irrefl _ (h.1.trans h.2)⟩

def beadSimplex (a b : Fin (T.N + 1)) : (Δ[T.N] : SSet.{u}) _⦋(b : ℕ) - a⦌ :=
  stdSimplex.objMk ⟨fun k ↦ ⟨min (a + k) T.N, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    fun k l h ↦ by simp only [Fin.mk_le_mk]; exact min_le_min_right _ (Nat.add_le_add_left h _)⟩

def split (S : Finset (Fin (T.N + 1))) (h : T.joins ⊆ S) : Necklace :=
  ⟨T.N, S, h T.zero_mem, h T.last_mem⟩

noncomputable def restrictEmb (S : Finset (Fin (T.N + 1))) (h : T.joins ⊆ S) :
    Fin (S.card - 1 + 1) ↪o Fin (T.N + 1) :=
  S.orderEmbOfFin (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨0, h T.zero_mem⟩)).symm

noncomputable def restrict (S : Finset (Fin (T.N + 1))) (h : T.joins ⊆ S) : Necklace where
  N := S.card - 1
  joins := T.joins.preimage (T.restrictEmb S h) (T.restrictEmb S h).injective.injOn
  zero_mem := by
    obtain ⟨k, hk⟩ : (0 : Fin (T.N + 1)) ∈ Set.range (T.restrictEmb S h) := by
      rw [restrictEmb, Finset.range_orderEmbOfFin]; exact h T.zero_mem
    have h0 : T.restrictEmb S h 0 = 0 :=
      le_antisymm (hk ▸ (T.restrictEmb S h).monotone (Fin.zero_le k)) (Fin.zero_le _)
    simpa only [Finset.mem_preimage, h0] using T.zero_mem
  last_mem := by
    obtain ⟨k, hk⟩ : Fin.last T.N ∈ Set.range (T.restrictEmb S h) := by
      rw [restrictEmb, Finset.range_orderEmbOfFin]; exact h T.last_mem
    have hl : T.restrictEmb S h (Fin.last _) = Fin.last T.N :=
      le_antisymm (Fin.le_last _) (hk ▸ (T.restrictEmb S h).monotone (Fin.le_last k))
    simpa only [Finset.mem_preimage, hl] using T.last_mem

end Necklace

structure NecklaceIn (X : SSet.{u}) (x y : X _⦋0⦌) where
  toNecklace : Necklace
  map : (toNecklace.toSubcomplex : SSet.{u}) ⟶ X
  map_first : map.app _ (toNecklace.vertex 0) = x
  map_last : map.app _ (toNecklace.vertex (Fin.last _)) = y

namespace NecklaceIn

variable {X : SSet.{u}} {x y : X _⦋0⦌}

def IsTotallyNonDegenerate (f : NecklaceIn X x y) : Prop :=
  ∀ a ∈ f.toNecklace.joins, ∀ b ∈ f.toNecklace.joins, a < b →
    (∀ c ∈ f.toNecklace.joins, ¬ (a < c ∧ c < b)) → ∀ h : f.toNecklace.beadSimplex a b ∈
    f.toNecklace.toSubcomplex.obj _, f.map.app _ ⟨_, h⟩ ∈ X.nonDegenerate ((b : ℕ) - a)

def split (f : NecklaceIn X x y) (S : Finset (Fin (f.toNecklace.N + 1)))
    (h : f.toNecklace.joins ⊆ S) : NecklaceIn X x y where
  toNecklace := f.toNecklace.split S h
  map := Subcomplex.homOfLE (S₂ := f.1.toSubcomplex) (fun _ _ hσ c hc ↦ hσ c (h hc)) ≫ f.map
  map_first := f.map_first
  map_last := f.map_last

noncomputable def restrict (f : NecklaceIn X x y) (S : Finset (Fin (f.toNecklace.N + 1)))
    (h : f.toNecklace.joins ⊆ S) : NecklaceIn X x y where
  toNecklace := f.toNecklace.restrict S h
  map := Subcomplex.lift ((f.toNecklace.restrict S h).toSubcomplex.ι ≫
      stdSimplex.map (SimplexCategory.mkHom (f.toNecklace.restrictEmb S h).toOrderHom))
    (by
      rintro _ _ ⟨σ, rfl⟩ c hc p q hpq
      obtain ⟨k, rfl⟩ : c ∈ Set.range (f.toNecklace.restrictEmb S h) := by
        rw [Necklace.restrictEmb, Finset.range_orderEmbOfFin]; exact h hc
      have hk : k ∈ (f.toNecklace.restrict S h).joins := by
        show k ∈ f.toNecklace.joins.preimage _ (f.toNecklace.restrictEmb S h).injective.injOn
        exact Finset.mem_preimage.mpr hc
      exact σ.2 k hk p q ⟨(f.toNecklace.restrictEmb S h).lt_iff_lt.mp hpq.1,
        (f.toNecklace.restrictEmb S h).lt_iff_lt.mp hpq.2⟩) ≫ f.map
  map_first := by
    refine Eq.trans (congrArg (f.map.app _) (Subtype.ext (stdSimplex.ext _ _ fun _ ↦ ?_)))
      f.map_first
    show f.toNecklace.restrictEmb S h 0 = 0
    obtain ⟨k, hk⟩ : (0 : Fin (f.toNecklace.N + 1)) ∈ Set.range (f.toNecklace.restrictEmb S h) := by
      rw [Necklace.restrictEmb, Finset.range_orderEmbOfFin]; exact h f.toNecklace.zero_mem
    exact le_antisymm (hk ▸ (f.toNecklace.restrictEmb S h).monotone (Fin.zero_le k)) (Fin.zero_le _)
  map_last := by
    refine Eq.trans (congrArg (f.map.app _) (Subtype.ext (stdSimplex.ext _ _ fun _ ↦ ?_)))
      f.map_last
    show f.toNecklace.restrictEmb S h (Fin.last _) = Fin.last _
    obtain ⟨k, hk⟩ : Fin.last f.toNecklace.N ∈ Set.range (f.toNecklace.restrictEmb S h) := by
      rw [Necklace.restrictEmb, Finset.range_orderEmbOfFin]; exact h f.toNecklace.last_mem
    exact le_antisymm (Fin.le_last _) (hk ▸ (f.toNecklace.restrictEmb S h).monotone (Fin.le_last k))

end NecklaceIn

structure FlaggedNecklace (X : SSet.{u}) (x y : X _⦋0⦌) (n : ℕ) extends NecklaceIn X x y where
  flag : Fin (n + 1) → Finset (Fin (toNecklace.N + 1))
  flag_mono : Monotone flag
  joins_eq : flag 0 = toNecklace.joins
  flag_last : flag (Fin.last n) = Finset.univ

namespace FlaggedNecklace

variable {X : SSet.{u}} {x y : X _⦋0⦌} {n : ℕ}

def faceZero (F : FlaggedNecklace X x y (n + 1)) : FlaggedNecklace X x y n where
  toNecklaceIn := F.toNecklaceIn.split (F.flag 1)
    (F.joins_eq.ge.trans (F.flag_mono (Fin.zero_le _)))
  flag k := F.flag k.succ
  flag_mono _ _ h := F.flag_mono (Fin.succ_le_succ_iff.mpr h)
  joins_eq := congrArg F.flag Fin.succ_zero_eq_one'
  flag_last := F.flag_last

def innerFace (F : FlaggedNecklace X x y (n + 1)) (i : Fin (n + 2)) (h₀ : i ≠ 0)
    (hl : i ≠ Fin.last _) : FlaggedNecklace X x y n where
  toNecklaceIn := F.toNecklaceIn
  flag k := F.flag (i.succAbove k)
  flag_mono := F.flag_mono.comp (Fin.strictMono_succAbove i).monotone
  joins_eq := by simpa only [Fin.succAbove_ne_zero_zero h₀] using F.joins_eq
  flag_last := by simpa only [Fin.succAbove_ne_last_last hl] using F.flag_last

noncomputable def lastFace (F : FlaggedNecklace X x y (n + 1)) : FlaggedNecklace X x y n where
  toNecklaceIn := F.toNecklaceIn.restrict (F.flag (Fin.last n).castSucc)
    (F.joins_eq.ge.trans (F.flag_mono (Fin.zero_le _)))
  flag k := (F.flag k.castSucc).preimage (F.toNecklace.restrictEmb _ _)
    (F.toNecklace.restrictEmb _ (F.joins_eq.ge.trans (F.flag_mono (Fin.zero_le _)))).injective.injOn
  flag_mono _ _ h _ hj := Finset.mem_preimage.mpr
    (F.flag_mono (Fin.castSucc_le_castSucc_iff.mpr h) (Finset.mem_preimage.mp hj))
  joins_eq := by simp only [Fin.castSucc_zero, F.joins_eq]; rfl
  flag_last := Finset.eq_univ_of_forall fun _ ↦
    Finset.mem_preimage.mpr (Finset.orderEmbOfFin_mem _ _ _)

def degeneracy (i : Fin (n + 1)) (F : FlaggedNecklace X x y n) : FlaggedNecklace X x y (n + 1) where
  toNecklaceIn := F.toNecklaceIn
  flag k := F.flag (i.predAbove k)
  flag_mono := F.flag_mono.comp (Fin.predAbove_right_monotone i)
  joins_eq := by simpa only [Fin.predAbove_right_zero] using F.joins_eq
  flag_last := by simpa only [Fin.predAbove_right_last] using F.flag_last

end FlaggedNecklace

noncomputable def rightHomCell (n : ℕ) : SSet.{u} :=
  pushout (stdSimplex.face.{u} (Finset.univ.erase (Fin.last (n + 1)))).ι
    (SSet.const (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))

noncomputable def rightHomCell.source (n : ℕ) : (rightHomCell.{u} n) _⦋0⦌ :=
  (pushout.inr _ _ : Δ[0] ⟶ rightHomCell.{u} n).app _ (stdSimplex.obj₀Equiv.symm 0)

noncomputable def rightHomCell.target (n : ℕ) : (rightHomCell.{u} n) _⦋0⦌ :=
  (pushout.inl _ _ : Δ[n + 1] ⟶ rightHomCell.{u} n).app _
    (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))

set_option backward.isDefEq.respectTransparency false in
noncomputable def rightHomCellFunctor : SimplexCategory ⥤ SSet.{u} where
  obj n := rightHomCell n.len
  map {m n} f := pushout.desc (stdSimplex.map (SimplexCategory.addTop.map f) ≫ pushout.inl _ _)
    (pushout.inr _ _) (by
      have hle : Subcomplex.range
          ((stdSimplex.face.{u} (Finset.univ.erase (Fin.last (m.len + 1)))).ι ≫
            stdSimplex.map (SimplexCategory.addTop.map f)) ≤
          stdSimplex.face (Finset.univ.erase (Fin.last (n.len + 1))) := by
        rintro ⟨d⟩ _ ⟨σ, rfl⟩
        induction d using SimplexCategory.rec with | _ d => ?_
        have hσ := (stdSimplex.mem_face_iff _ _).1 σ.2
        refine (stdSimplex.mem_face_iff _ _).2 fun i ↦ ?_
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase (hσ i))
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        show (SimplexCategory.addTop.map f).toOrderHom (σ.1 i) ≠ _
        rw [← hj, SimplexCategory.addTop_map_apply_castSucc]
        exact Fin.castSucc_ne_last _
      calc _ = Subcomplex.lift _ hle ≫ _ ≫ pushout.inl _ _ :=
            (Subcomplex.lift_ι_assoc _ hle _).symm
        _ = Subcomplex.lift _ hle ≫ SSet.const _ ≫ pushout.inr _ _ :=
            congrArg (Subcomplex.lift _ hle ≫ ·) pushout.condition
        _ = _ := (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ pushout.inr _ _) (SSet.comp_const _ _)))
  map_id n := pushout.hom_ext
    (by
      rw [pushout.inl_desc, CategoryTheory.Functor.map_id]
      erw [CategoryTheory.Functor.map_id, Category.id_comp])
    (by rw [pushout.inr_desc]; exact (Category.comp_id _).symm)
  map_comp f g := pushout.hom_ext
    (by simp only [pushout.inl_desc, pushout.inl_desc_assoc, CategoryTheory.Functor.map_comp,
      Category.assoc])
    (by simp only [pushout.inr_desc, pushout.inr_desc_assoc])

noncomputable abbrev straighteningQ (n : ℕ) (R : Rigidification (rightHomCell.{u} n)) :
    SSet.{u} :=
  sHom (R.obj (rightHomCell.source n)) (R.obj (rightHomCell.target n))

noncomputable def straighteningQFunctor (R : ∀ n, Rigidification (rightHomCell.{u} n)) :
    SimplexCategory ⥤ SSet.{u} where
  obj n := straighteningQ n.len (R n.len)
  map {m n} f := (Rigidification.map (rightHomCellFunctor.map f) (R m.len) (R n.len)).map _ _ ≫
    eqToHom (by
      have hobj : ∀ v, (Rigidification.map (rightHomCellFunctor.map f) (R m.len) (R n.len)).obj
          ((R m.len).obj v) = (R n.len).obj ((rightHomCellFunctor.map f).app _ v) := fun v ↦
        congrArg (fun F ↦ EnrichedFunctor.obj F (SimplicialThickening.mk (ULift.up 0)))
          ((R m.len).fac (rightHomCellFunctor.map f ≫ (R n.len).unit) (op ⦋0⦌) v)
      have hs : (rightHomCellFunctor.map f).app _ (rightHomCell.source m.len) =
          rightHomCell.source n.len :=
        congrArg (fun g : Δ[0] ⟶ rightHomCell.{u} n.len ↦ g.app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) (pushout.inr_desc _ _ _)
      have ht : (rightHomCellFunctor.map f).app _ (rightHomCell.target m.len) =
          rightHomCell.target n.len :=
        (congrArg (fun g : Δ[m.len + 1] ⟶ rightHomCell.{u} n.len ↦ g.app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm (Fin.last (m.len + 1)))) (pushout.inl_desc _ _ _)).trans
          (congrArg (fun k ↦ (pushout.inl _ _ : Δ[n.len + 1] ⟶ rightHomCell.{u} n.len).app _
            (stdSimplex.obj₀Equiv.symm k)) (SimplexCategory.addTop_map_apply_last f))
      rw [hobj, hobj, hs, ht])
  map_id n := by
    have hF : Rigidification.map (rightHomCellFunctor.map (𝟙 n)) (R n.len) (R n.len) =
        EnrichedFunctor.id SSet.{u} _ :=
      ((R n.len).uniq _ _ fun k σ ↦ by
        rw [CategoryTheory.Functor.map_id, Category.id_comp]; rfl).symm
    have key : ∀ {C : Type u} [EnrichedCategory SSet.{u} C] (F : EnrichedFunctor SSet.{u} C C),
        F = EnrichedFunctor.id SSet.{u} C → ∀ (a b : C) h, F.map a b ≫ eqToHom h = 𝟙 _ := by
      intro C _ F hF a b h; subst hF; exact Category.comp_id _
    exact key _ hF _ _ _
  map_comp {l m n} f g := by
    have hF : Rigidification.map (rightHomCellFunctor.map (f ≫ g)) (R l.len) (R n.len) =
        (Rigidification.map (rightHomCellFunctor.map f) (R l.len) (R m.len)).comp SSet.{u}
          (Rigidification.map (rightHomCellFunctor.map g) (R m.len) (R n.len)) :=
      ((R l.len).uniq _ _ fun k σ ↦ by
        change EnrichedFunctor.comp SSet.{u} (EnrichedFunctor.comp SSet.{u}
          ((R l.len).unit.app k σ) ((R l.len).desc (rightHomCellFunctor.map f ≫ (R m.len).unit)))
          (Rigidification.map (rightHomCellFunctor.map g) _ _) = _
        rw [(R l.len).fac]
        change EnrichedFunctor.comp SSet.{u} ((R m.len).unit.app k
          ((rightHomCellFunctor.map f).app k σ)) ((R m.len).desc _) = _
        exact ((R m.len).fac _ k _).trans (congrArg (fun φ : rightHomCellFunctor.obj l ⟶
          rightHomCellFunctor.obj n ↦ (φ ≫ (R n.len).unit).app k σ)
          (rightHomCellFunctor.map_comp f g)).symm).symm
    have hobj : ∀ {m n : SimplexCategory} (f : m ⟶ n) v,
        (Rigidification.map (rightHomCellFunctor.map f) (R m.len) (R n.len)).obj
          ((R m.len).obj v) = (R n.len).obj ((rightHomCellFunctor.map f).app _ v) := fun f v ↦
      congrArg (fun F ↦ EnrichedFunctor.obj F (SimplicialThickening.mk (ULift.up 0)))
        ((R _).fac (rightHomCellFunctor.map f ≫ (R _).unit) (op ⦋0⦌) v)
    have hs : ∀ {m n : SimplexCategory} (f : m ⟶ n),
        (rightHomCellFunctor.map f).app _ (rightHomCell.source m.len) =
          rightHomCell.source n.len := fun {_ n} _ ↦
      congrArg (fun g : Δ[0] ⟶ rightHomCell.{u} n.len ↦ g.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) (pushout.inr_desc _ _ _)
    have ht : ∀ {m n : SimplexCategory} (f : m ⟶ n),
        (rightHomCellFunctor.map f).app _ (rightHomCell.target m.len) =
          rightHomCell.target n.len := fun {m n} f ↦
      (congrArg (fun g : Δ[m.len + 1] ⟶ rightHomCell.{u} n.len ↦ g.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm (Fin.last (m.len + 1)))) (pushout.inl_desc _ _ _)).trans
        (congrArg (fun k ↦ (pushout.inl _ _ : Δ[n.len + 1] ⟶ rightHomCell.{u} n.len).app _
          (stdSimplex.obj₀Equiv.symm k)) (SimplexCategory.addTop_map_apply_last f))
    have key : ∀ {C D E : Type u} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
        [EnrichedCategory SSet.{u} E] (F : EnrichedFunctor SSet.{u} C D)
        (G : EnrichedFunctor SSet.{u} D E) (H : EnrichedFunctor SSet.{u} C E),
        H = F.comp SSet.{u} G → ∀ (a b : C) (a' b' : D) (a'' b'' : E), F.obj a = a' →
        F.obj b = b' → G.obj a' = a'' → G.obj b' = b'' →
        ∀ (h₁ : (H.obj a ⟶[SSet.{u}] H.obj b) = (a'' ⟶[SSet.{u}] b''))
          (h₂ : (F.obj a ⟶[SSet.{u}] F.obj b) = (a' ⟶[SSet.{u}] b'))
          (h₃ : (G.obj a' ⟶[SSet.{u}] G.obj b') = (a'' ⟶[SSet.{u}] b'')),
        H.map a b ≫ eqToHom h₁ = (F.map a b ≫ eqToHom h₂) ≫ (G.map a' b' ≫ eqToHom h₃) := by
      intro C D E _ _ _ F G H hH a b a' b' a'' b'' ha hb ha' hb' h₁ h₂ h₃
      subst hH ha hb ha' hb'
      simp only [EnrichedFunctor.comp_map, eqToHom_refl, Category.comp_id]
      exact Category.comp_id _
    exact key _ _ _ hF _ _ _ _ _ _ ((hobj f _).trans (congrArg _ (hs f)))
      ((hobj f _).trans (congrArg _ (ht f))) ((hobj g _).trans (congrArg _ (hs g)))
      ((hobj g _).trans (congrArg _ (ht g))) _ _ _

set_option backward.isDefEq.respectTransparency.types false in
noncomputable def straighteningOverPoint (Q : SimplexCategory ⥤ SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  stdSimplex.leftKanExtension Q

set_option backward.isDefEq.respectTransparency.types false in
noncomputable def straighteningZ (Q : SimplexCategory ⥤ SSet.{u}) (X : SSet.{u}) (x y : X _⦋0⦌) :
    SSet.{u} :=
  (straighteningOverPoint Q).obj (homR X x y)

end SSet
