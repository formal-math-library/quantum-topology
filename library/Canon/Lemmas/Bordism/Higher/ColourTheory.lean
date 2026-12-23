import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.LabelPart
import Canon.Lemmas.Bordism.Higher.TwoColourTarget
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.IdentityInvertible

/-!
# Theories that record where given colours occur

For bordisms cut along two directions and coloured by `Bool`, and a set `C` of colours, a tuple
is sent to the monotone truth values: for a set of entries, intervals `i ≤ j` of the first
direction and an interval of the second, whether every colour of `C` occurs there.  A 1-morphism
of the target is invertible only if what holds over both of its intervals holds over one, so a
1-morphism between empty manifolds has an invertible value when some colour of `C` does not
occur on it, and not when all of them do.

## Main definitions and results

* `HigherBord.colourTrans`: the theory.
* `HigherBord.isInvertible_colours`, `HigherBord.not_isInvertible_colours`: its values.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat

namespace HigherBord

variable {m m' : ℕ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Bool → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n l : ℕ}

/-- Each colour of `C` occurs in the entries `S` over the given intervals. -/
def StableStrTuple.colours {k : Fin (1 + 1) → ℕ} (C : Set Bool)
    (p : StableStrTuple F E n (1 + 1) m k l) : TwoColourValues m (k 0) (k 1) :=
  ⟨fun S i j _ u => ∀ c ∈ C, ∃ β ∈ S, HasLabel p.1.1 {c} i j u (p.1.2 β),
    fun _ _ _ _ _ _ _ _ hi hj h c hc => (h c hc).imp fun _ hβ => ⟨hβ.1, hβ.2.mono hi hj⟩⟩

/-- Having a label passes to selected intervals exactly by selecting the intervals. -/
theorem StableStrTuple.colours_reindex (C : Set Bool) {k k' : Fin (1 + 1) → ℕ}
    (g : ∀ i : Fin (1 + 1), Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n (1 + 1) m k l) :
    (p.reindex g).colours C = (p.colours C).reindex (g 0) (g 1) := by
  refine Subtype.ext (funext fun S => funext fun i => funext fun j => funext fun hij =>
    funext fun u => propext (forall_congr' fun c => forall_congr' fun _ => exists_congr fun β => and_congr_right' ?_))
  constructor
  · rintro ⟨z, hz, hzU, hbox⟩
    exact ⟨z, hz.1, hzU, hbox⟩
  · rintro ⟨z, hz, hzU, ⟨h0, h0'⟩, h1, h1'⟩
    refine ⟨z, ⟨hz, fun x => ?_⟩, hzU, ⟨h0, h0'⟩, h1, h1'⟩
    fin_cases x
    · exact ⟨((p.1.1 0).a_mono _ _ ((g 0).monotone (Fin.zero_le i)) _).trans_lt h0,
        h0'.trans_le ((p.1.1 0).b_mono _ _ ((g 0).monotone (Fin.le_last j)) _)⟩
    · exact ⟨((p.1.1 1).a_mono _ _ ((g 1).monotone (Fin.zero_le u)) _).trans_lt h1,
        h1'.trans_le ((p.1.1 1).b_mono _ _ ((g 1).monotone (Fin.le_last u)) _)⟩

/-- Colours occur along the whole family or nowhere. -/
theorem StableStrTuple.colours_spatial (C : Set Bool) {k : Fin (1 + 1) → ℕ} {l' : ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) (p : StableStrTuple F E n (1 + 1) m k l) :
    (p.spatial f).colours C = p.colours C := by
  refine Subtype.ext (funext fun S => funext fun i => funext fun j => funext fun hij =>
    funext fun u => propext (forall_congr' fun c => forall_congr' fun _ => exists_congr fun β => and_congr_right' ?_))
  exact p.hasLabel_spatial_iff (isClopen_discrete _) hij u β f

/-- The colours of unions are those of the entries in the fibres. -/
theorem StableStrTuple.colours_gamma (C : Set Bool) {k : Fin (1 + 1) → ℕ}
    (f : Fin (m + 1) → Fin (m' + 1)) (p : StableStrTuple F E n (1 + 1) m k l) :
    (StableStrTuple.gamma f p).colours C = (p.colours C).gamma f := by
  refine Subtype.ext (funext fun S => funext fun i => funext fun j => funext fun hij =>
    funext fun u => propext (forall_congr' fun c => forall_congr' fun _ => ?_))
  constructor
  · rintro ⟨β', hβ', z, hz, h⟩
    obtain ⟨β, hf, hz⟩ := Set.mem_iUnion₂.1 hz
    exact ⟨β, ⟨β', hβ', hf⟩, z, hz, h⟩
  · rintro ⟨β, ⟨β', hβ', hf⟩, z, hz, h⟩
    exact ⟨β', hβ', z, Set.mem_iUnion₂.2 ⟨β, hf, hz⟩, h⟩

variable (F E n) in
/-- The theory that records where all colours of `C` occur. -/
noncomputable def colourTrans (C : Set Bool) :
    PBordStrGamma F E n (1 + 1) ⟶ twoColourTarget where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (StableStrTuple.colours C)
          naturality := fun L L' e => by
            ext p : 3
            exact StableStrTuple.colours_spatial C e.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StableStrTuple.colours_reindex C (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact StableStrTuple.colours_gamma C f.hom.toFun p

/-- The simplicial space of 1-morphisms of the target. -/
noncomputable abbrev twoColourLine : SimplicialObject SSet.{0} :=
  (twoColourTarget.obj (1 : ℕ)).cellLine 1

/-- An invertible 1-morphism of the target: what holds over both intervals holds over the
first. -/
theorem source_of_isInvertible_twoColourLine {e : (twoColourLine _⦋1⦌) _⦋0⦌}
    (h : IsInvertible twoColourLine e) (S : Set (Fin 1)) (u) (he : e.1 S 0 1 (Fin.zero_le _) u) :
    e.1 S 0 0 le_rfl u := by
  obtain ⟨⟨g, t, h1, -, h3⟩, -⟩ := h
  let L := twoColourLine
  have key : ∀ {x y : (L _⦋0⦌) _⦋0⦌} {p q : (mapSpace L x y) _⦋0⦌},
      SSet.π₀.mk p = SSet.π₀.mk q →
        (hoPullback.fst _ _).app (op ⦋0⦌) p = (hoPullback.fst _ _).app (op ⦋0⦌) q :=
    fun h => congrArg (π₀DiscreteEquiv _)
      ((SSet.mapπ₀_mk _ _).symm.trans
        ((congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h).trans (SSet.mapπ₀_mk _ _)))
  let T := (hoPullback.fst _ _).app (op ⦋0⦌) t
  have hfirst : (hoPullback.fst _ _).app (op ⦋0⦌)
      ((compSpace.first L _ _ _).app (op ⦋0⦌) t) = (L.δ 2).app (op ⦋0⦌) T :=
    congrArg (fun φ : compSpace L _ _ _ ⟶ L _⦋1⦌ => φ.app (op ⦋0⦌) t)
      (show compSpace.first L _ _ _ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ L.δ 2 by
        unfold compSpace.first
        exact hoPullback.map_fst _ _ _ _ _)
  have hcomp : (hoPullback.fst _ _).app (op ⦋0⦌)
      ((compSpace.composite L _ _ _).app (op ⦋0⦌) t) = (L.δ 1).app (op ⦋0⦌) T :=
    congrArg (fun φ : compSpace L _ _ _ ⟶ L _⦋1⦌ => φ.app (op ⦋0⦌) t)
      (show compSpace.composite L _ _ _ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ L.δ 1 by
        unfold compSpace.composite
        exact hoPullback.map_fst _ _ _ _ _)
  have hedge : (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.ofEdge L e) = e := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [hoPullback.lift_fst, SSet.yonedaEquiv_const]
  have hid : (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.idPoint L (edgeSource L e)) =
      (L.σ 0).app (op ⦋0⦌) (edgeSource L e) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [hoPullback.lift_fst, SSet.yonedaEquiv_const]
  have e1 : (L.δ 2).app (op ⦋0⦌) T = e := hfirst.symm.trans ((key h1).trans hedge)
  have e3 : (L.δ 1).app (op ⦋0⦌) T = (L.σ 0).app (op ⦋0⦌) (edgeSource L e) :=
    hcomp.symm.trans ((key h3).trans hid)
  rw [← e1] at he
  have h' : ((L.δ 1).app (op ⦋0⦌) T).1 S 0 1 (Fin.zero_le _) u :=
    T.2 S _ _ _ _ _ _ _ le_rfl (show (1 : Fin 3) ≤ 2 by decide) he
  rw [e3] at h'
  exact h'

/-- Where a colour of `C` does not occur the value is invertible. -/
theorem isInvertible_colours {C : Set Bool}
    (p : ((((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌) {c : Bool} (hc : c ∈ C)
    (hp : ∀ z ∈ p.1.2 0, z.2.proj ≠ c) :
    IsInvertible twoColourLine (StableStrTuple.colours C p) := by
  have hfalse : ∀ S i i' h u, ¬ (StableStrTuple.colours C p).1 S i i' h u := by
    intro S i i' h u hall
    obtain ⟨β, -, z, hz, hzc, -⟩ := hall c hc
    obtain rfl : β = 0 := Subsingleton.elim _ _
    exact hp z hz hzc
  let x : (twoColourLine _⦋0⦌) _⦋0⦌ :=
    (⟨fun _ _ _ _ _ => False, fun _ _ _ _ _ _ _ _ _ _ h => h⟩ : TwoColourValues 1 0 0)
  have he : StableStrTuple.colours C p = (twoColourLine.σ 0).app (op ⦋0⦌) x :=
    Subtype.ext (funext fun S => funext fun i => funext fun i' => funext fun h => funext fun u =>
      propext (iff_of_false (hfalse S i i' h u) id))
  rw [he]
  exact isInvertible_σ_zero _ x

/-- Where all colours of `C` occur, away from source and target, the value is not invertible. -/
theorem not_isInvertible_colours {C : Set Bool} {c₀ : Bool} (hc₀ : c₀ ∈ C)
    (p : ((((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
    (hbetween : ∀ y ∈ GraphInf.support F E (p.1.2 0),
      (p.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0)
    (hc : ∀ c ∈ C, ∃ z ∈ p.1.2 0, z.2.proj = c) :
    ¬ IsInvertible twoColourLine (StableStrTuple.colours C p) := by
  intro h
  have hbox : ∀ z ∈ p.1.2 0, z.1.1.2 ∈ boxFamily p.1.1 := by
    obtain ⟨⟨r, hr⟩, -⟩ := p.2
    obtain ⟨σ, hI, hG⟩ := hr 0
    intro z hz
    rw [← hG] at hz
    obtain ⟨q, rfl⟩ := hz
    rw [← hI]
    exact σ.subset_box _ q.2.1
  have he : (StableStrTuple.colours C p).1 Set.univ 0 1 (Fin.zero_le _) 0 := fun c hcC => by
    obtain ⟨z, hz, hzc⟩ := hc c hcC
    exact ⟨0, trivial, z, hz, hzc, hbox z hz 0, hbox z hz 1⟩
  obtain ⟨β, -, z, hz, -, h0, -⟩ := source_of_isInvertible_twoColourLine h Set.univ 0 he c₀ hc₀
  obtain rfl : β = 0 := Subsingleton.elim _ _
  have h1 := hbetween z.1.1 ⟨z, hz, rfl⟩
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at h0
  exact (h1.trans h0.2).false

end HigherBord
