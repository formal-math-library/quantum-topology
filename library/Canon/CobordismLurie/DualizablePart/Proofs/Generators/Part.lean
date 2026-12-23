import Canon.CobordismLurie.DualizablePart.Proofs.Generators.Faces
import Canon.CobordismLurie.DualizablePart.Proofs.ImagesPart
import Canon.HigherCat.DualizableObject
import Canon.HigherCat.NFold.Witnesses.CompleteObjects

/-!
# Full dualizability from cells with adjoints among them

An object of a symmetric monoidal complete n-fold Segal space is fully dualizable when it lies,
as a 1-morphism of the bar construction, in sets of morphisms of every dimension each of which is
a left and a right adjoint with partner, unit and counit again in them.  The points over the part
which these morphisms generate form a symmetric monoidal complete space with duals.

## Main results

* `CobordismLurie.DualizablePart.HasAdjointsAmong.map`
* `CobordismLurie.DualizablePart.exists_dual_of_cells`
* `CobordismLurie.DualizablePart.isFullyDualizable_of_adjointsAmong`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (ClosedComponents)
open HigherCat (IsSymmetricMonoidal HasDuals)
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismGeneral.DualPart

noncomputable section

namespace CobordismLurie.DualizablePart

variable {N : ℕ} {Z Z' : NUpleSimplicialSpace.{0} N}
  {G : ∀ k, Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌))}

/-- Images of sets of morphisms with adjoints among them have adjoints among them. -/
theorem HasAdjointsAmong.map (Φ : Z ⟶ Z') (h : HasAdjointsAmong G) :
    HasAdjointsAmong (Z := Z') fun k =>
      SSet.mapπ₀ (((cellsMap k Φ).app (op ⦋1⦌)).app (op ⦋0⦌)) '' G k := by
  rintro k hk hkN _ ⟨c, hc, rfl⟩
  have raised : ∀ (u : HoArrow ((Z.cells k) _⦋1⦌)), raise u.edgeClass ∈ G (k + 1) →
      raise (u.map ((cellsMap k Φ).app (op ⦋1⦌))).edgeClass ∈
        SSet.mapπ₀ (((cellsMap (k + 1) Φ).app (op ⦋1⦌)).app (op ⦋0⦌)) '' G (k + 1) :=
    fun u hu => ⟨_, hu, by
      rw [FusionFieldTheory.edgeClass_map]
      exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans
        ((congrArg (SSet.mapπ₀ · u.edgeClass) (Φ.naturality _)).trans
          (SSet.mapπ₀_comp_apply _ _ _))⟩
  have key : ∀ {p q p' q' : Fin 5},
      (∃ (ω : levelPoint (Z.cells k) 4) (η ε : HoArrow ((Z.cells k) _⦋1⦌)),
        UnitCounitCellOf (Z.cells k) ω η ε ∧ SSet.π₀.mk (edgeOf (Z.cells k) ω p q) = c ∧
        SSet.π₀.mk (edgeOf (Z.cells k) ω p' q') ∈ G k ∧
        raise η.edgeClass ∈ G (k + 1) ∧ raise ε.edgeClass ∈ G (k + 1)) →
      ∃ (ω : levelPoint (Z'.cells k) 4) (η ε : HoArrow ((Z'.cells k) _⦋1⦌)),
        UnitCounitCellOf (Z'.cells k) ω η ε ∧
        SSet.π₀.mk (edgeOf (Z'.cells k) ω p q) =
          SSet.mapπ₀ (((cellsMap k Φ).app (op ⦋1⦌)).app (op ⦋0⦌)) c ∧
        SSet.π₀.mk (edgeOf (Z'.cells k) ω p' q') ∈
          SSet.mapπ₀ (((cellsMap k Φ).app (op ⦋1⦌)).app (op ⦋0⦌)) '' G k ∧
        raise η.edgeClass ∈
          SSet.mapπ₀ (((cellsMap (k + 1) Φ).app (op ⦋1⦌)).app (op ⦋0⦌)) '' G (k + 1) ∧
        raise ε.edgeClass ∈
          SSet.mapπ₀ (((cellsMap (k + 1) Φ).app (op ⦋1⦌)).app (op ⦋0⦌)) '' G (k + 1) := by
    rintro p q p' q' ⟨ω, η, ε, hω, rfl, h₂, hη, hε⟩
    exact ⟨_, _, _, UnitCounitCellOf.map (cellsMap k Φ) hω, π₀_mk_edgeOf_map _ ω p q,
      ⟨_, h₂, (π₀_mk_edgeOf_map _ ω p' q').symm⟩, raised η hη, raised ε hε⟩
  obtain ⟨hl, hr⟩ := h k hk hkN c hc
  exact ⟨key hl, key hr⟩

variable {n : ℕ}

/-- **A simplex whose nondegenerate cells have adjoints among given ones lies in a part with
duals.** -/
theorem exists_dual_of_cells (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (hC : IsSymmetricMonoidalComplete C)
    (G : ∀ k, Set (SSet.π₀ ((((deloopingSpace C).cells k) _⦋1⦌) _⦋0⦌)))
    (hG : HasAdjointsAmong G) (K : MultiSimplex (n + 1)) (c : ((C.obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (hc : ∀ k, 0 < k → k ≤ n + 2 → ∀ (θ : (cellIndexFunctor k (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶
      levelIndex 1 K) [IsSplitMono θ],
        SSet.π₀.mk (((deloopingSpace C).map θ.op).app (op ⦋0⦌) c) ∈ G k) :
    ∃ (D : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (ι : D ⟶ C),
      IsSymmetricMonoidalComplete D ∧ HasDuals D ∧
        c ∈ Set.range (((ι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌)) := by
  obtain ⟨P, s, hP, hPs, h0, hr⟩ := exists_pointed_model_resolution C hC
  let r := symmMonoidalFun.resolutionUnit C ≫ s
  let Φ : deloopingSpace C ⟶ P.deloop :=
    (deloopingSpaceFunctor (n + 1)).map r ≫ (deloopIso P).inv
  have hX := Canon.GammaSpace.isInjectivelyFibrant_deloop hP h0
  have hN := isNFoldSegalSpace_deloop hPs
  have kC : ∀ v, SSet.KanComplex ((deloopingSpace C).obj v) := fun v => (hC.2 _).2.1 _
  have hΦ : ∀ v, HigherCat.IsWeakEquivalence (Φ.app v) := fun v =>
    (hr _ _).comp (isWeakEquivalence_of_isIso ((deloopIso P).inv.app v))
  have hcs : ∀ i : Fin (n + 2), 0 < (i : ℕ) → SatisfiesCSS P.deloop i := fun i hi k => by
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) (Fin.ne_of_gt hi)
    exact (isCompleteSegalSpace_iff_of_levelwise
      (Functor.whiskerLeft (sliceFunctor i.succ (zeroAfter i.succ k)).op Φ) (fun _ => kC _)
      (fun _ => hX.kanComplex_obj _) fun _ => hΦ _).1
        (satisfiesCSS_deloopingSpace_succ (B := C) (i := i) (fun m => (hC.2 m).2.2 i) k)
  let G' : ∀ k, Set (SSet.π₀ ((NUpleSimplicialSpace.cells k P.deloop _⦋1⦌) _⦋0⦌)) := fun k =>
    SSet.mapπ₀ (((cellsMap k Φ).app (op ⦋1⦌)).app (op ⦋0⦌)) '' G k
  let Q := stage G' (n + 1)
  have hQ : Q.IsSegalClosed := isSegalClosed_stage _
  have hcell : ∀ k, 0 < k → k ≤ n + 2 → ∀ (θ : (cellIndexFunctor k (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶
      levelIndex 1 K) [IsSplitMono θ], SSet.mapπ₀ (P.deloop.map θ.op) (SSet.π₀.mk
        ((Φ.app (op (levelIndex 1 K))).app (op ⦋0⦌) c)) ∈ G' k := fun k hk hkn θ _ =>
    ⟨_, hc k hk hkn θ, (SSet.mapπ₀_mk _ _).trans ((congrArg (fun f => SSet.π₀.mk
      (f.app (op ⦋0⦌) c)) (Φ.naturality θ.op)).trans (SSet.mapπ₀_mk _ _).symm)⟩
  have hpt : ∀ (L : MultiSimplex (n + 2)), L 0 = ⦋0⦌ →
      Subsingleton (SSet.π₀ (P.deloop.obj (op L))) := fun L hL => by
    obtain ⟨L, rfl⟩ : ∃ L', L = levelIndex 0 L' :=
      ⟨fun i => L i.succ, funext fun i => Fin.cases hL (fun _ => rfl) i⟩
    obtain ⟨_⟩ := h0 (op L) (op ⦋0⦌)
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := a.mk_surjective
    obtain ⟨b, rfl⟩ := b.mk_surjective
    exact congrArg _ (Subsingleton.elim (α := ((P.level 0).obj (op L)) _⦋0⦌) a b)
  have hmem : SSet.π₀.mk ((Φ.app (op (levelIndex 1 K))).app (op ⦋0⦌) c) ∈
      Q.carrier (levelIndex 1 K) := by
    let J := (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌)
    let θ : J ⟶ levelIndex 1 K := fun i => Fin.cases (motive := fun i => J i ⟶ levelIndex 1 K i)
      (𝟙 ⦋1⦌) (fun j => SimplexCategory.const _ (K j) 0) i
    have : IsSplitMono θ := .mk'
      { retraction := fun i => Fin.cases (motive := fun i => levelIndex 1 K i ⟶ J i)
          (𝟙 ⦋1⦌) (fun j => SimplexCategory.const (K j) _ 0) i
        id := funext fun i => Fin.cases (Category.comp_id (𝟙 (⦋1⦌ : SimplexCategory)))
          (fun j => hom_ext_of_eq_zero (by
            simp only [J, cellIndexFunctor, Functor.pi'_obj]
            split_ifs <;> first | rfl | (simp at *)) _ _) i }
    refine mem_stage_of_cells hN (fun a => ?_) _ hcell
    have := hpt ((cellIndexFunctor 0 (n + 2)).obj (⦋1⦌, ⦋0⦌)) (by simp [cellIndexFunctor])
    exact Subsingleton.elim _ a ▸ (stage G' 0).map_mem (fun i => SimplexCategory.const _ _ 0)
      (reached_subset_stage 0 (hcell 1 one_pos (by omega) θ))
  have hzero : ∀ (L : MultiSimplex (n + 1)) (a : SSet.π₀ ((P.level 0).obj (op L))),
      a ∈ Q.carrier (levelIndex 0 L) := fun L a => by
    have := hpt (levelIndex 0 L) rfl
    exact Subsingleton.elim (α := SSet.π₀ (P.deloop.obj (op (levelIndex 0 L)))) _ a ▸
      Q.map_mem (fun i => SimplexCategory.const _ _ 0 : levelIndex 0 L ⟶ levelIndex 1 K) hmem
  obtain ⟨D, ι, hι⟩ := exists_partOver Q hQ hzero r
  have hD := isSymmetricMonoidalComplete_partOver Q r hι hC hP hPs hr hQ hzero
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K => (hD.2 m).2.1 K.unop
  obtain ⟨w, hw⟩ := Q.exists_comp_ι
    ((deloopingSpaceFunctor (n + 1)).map (ι ≫ r) ≫ (deloopIso P).inv) fun v y =>
      (mem_carrier_iff_of_heq Q (levelIndex_tail v.unop) HEq.rfl).1
        (((hι ((v.unop 0).len : ℕ) (op fun j => v.unop j.succ)).2 _).1 ⟨y, rfl⟩)
  have hwWE : ∀ v, HigherCat.IsWeakEquivalence (w.app v) := fun v => by
    refine isWeakEquivalence_toChosen Q r hι hC hP.kanComplex_obj hr ((v.unop 0).len : ℕ)
      (op fun j => v.unop j.succ) ?_ (u := w.app v) ?_
    · ext c
      exact (mem_carrier_iff_of_heq Q (levelIndex_tail v.unop) HEq.rfl).symm
    · exact (congrArg (fun t => t.app v) hw).trans (Category.comp_id _)
  exact ⟨D, ι, hD, ((hasDualCells_iff_deloopingSpace kD).2 fun k hk hkn =>
    (admitsAdjointCells_cells_iff k w (fun _ => kD _ _)
      (Q.isInjectivelyFibrant_space hX).kanComplex_obj hwWE).2
        (admitsAdjointCells_stage hX hN hcs (hG.map Φ) hk hkn)).hasDuals kD,
    ((hι (1 : ℕ) (op K)).2 c).2 hmem⟩

/-- **An object in a family of morphisms with adjoints among them is fully dualizable.** -/
theorem isFullyDualizable_of_adjointsAmong
    (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (hC : IsSymmetricMonoidalComplete C)
    (G : ∀ k, Set (SSet.π₀ ((((deloopingSpace C).cells k) _⦋1⦌) _⦋0⦌)))
    (hG : HasAdjointsAmong G) (x : (C.obj (1 : ℕ)).Obj)
    (hx : SSet.π₀.mk (deloopingArrow C x) ∈ G 1) : IsFullyDualizable C x := by
  obtain ⟨D, ι, hD, hd, d, hd'⟩ := exists_dual_of_cells C hC G hG (zeroIndex (n + 1)) x
    fun k hk hkn θ _ => by
      have hθ (i) : Mono (θ i) := inferInstanceAs (Mono ((Pi.eval _ i).map θ))
      obtain rfl : k = 1 := by
        by_contra hk1
        have := hθ 1
        have h := SimplexCategory.len_le_of_mono (θ 1)
        simp only [cellIndexFunctor, Functor.pi'_obj] at h
        split_ifs at h <;> first
          | (exact Nat.not_succ_le_zero 0 h)
          | (simp at *; omega)
      have h₀ : θ 0 = 𝟙 ⦋1⦌ := @SimplexCategory.eq_id_of_mono ⦋1⦌ (θ 0) (hθ 0)
      have e : (deloopingSpace C).map θ.op = (C.obj (1 : ℕ)).map
          (toZero fun i => (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) i.succ).op := by
        refine (congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
          (C.map (SegalGamma.ofSimplex.map f.op)).app (op (zeroIndex (n + 1))) ≫
            (C.obj (1 : ℕ)).map (Quiver.Hom.op fun j => θ j.succ)) h₀).trans ?_
        refine (congrArg (· ≫ (C.obj (1 : ℕ)).map (Quiver.Hom.op fun j => θ j.succ))
          ((congrArg (fun t => (C.map t).app (op (zeroIndex (n + 1))))
            (HigherCat.SegalGamma.ofSimplex.map_id (op ⦋1⦌))).trans (congrArg
              (fun t : C.obj (1 : ℕ) ⟶ C.obj (1 : ℕ) => t.app (op (zeroIndex (n + 1))))
                (C.map_id _)))).trans ((Category.id_comp _).trans ?_)
        exact congrArg (fun f => (C.obj (1 : ℕ)).map (Quiver.Hom.op f)) (hom_zeroIndex_ext _ _)
      exact (congrArg (fun f : (C.obj (1 : ℕ)).obj _ ⟶ (C.obj (1 : ℕ)).obj _ =>
        SSet.π₀.mk (f.app (op ⦋0⦌) x) ∈ G 1) e).mpr hx
  exact ⟨D, ι, d, hD.1, hd, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2
    (congrArg SSet.π₀.mk hd')⟩

end CobordismLurie.DualizablePart
