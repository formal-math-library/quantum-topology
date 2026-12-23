import Canon.CobordismSingularities.Collar.Proofs.CoordinateMove
import Canon.CobordismSingularities.Collar.Proofs.Double
import Canon.CobordismSingularities.Collar.Proofs.ProductFramed
import Canon.Lemmas.CobordismSingularities.Test.Reflect
import Canon.Lemmas.CobordismSingularities.Push

/-!
# Framed doubles in other coordinates, and back to bordisms with free boundary

Framed parts of symmetric doubles are moved to selected coordinates and relabelled.  Conversely
to `exists_doubles`, disjoint doubles symmetric in the first coordinate whose framed parts have
exact collars are the doubles of a tuple of framed bordisms with free boundary.

## Main definitions

* `CobordismSingularities.Collar.relabel a g`: a triple with another label and a moved value.

## Main results

* `CobordismSingularities.Collar.exists_pushed_doubles`: doubles in selected coordinates.
* `CobordismSingularities.Collar.IsFramedPart.relabel`: relabelled framed parts.
* `CobordismSingularities.Collar.exists_stableFrBdryTuple`: the bordism of collared doubles.
-/

open Bundle HigherBord Function

noncomputable section

namespace CobordismSingularities.Collar

open Test (halfBundle halfGraph IsLinearHalf IsCollared wallTriple reflPoint)
open CobordismProgram.Fold (frameCoord)

variable {r N d l h : ℕ} {K : Fin d → ℕ}

/-- A sequence supported where `f` is the identity is not moved by it. -/
theorem push_eq_self {f : ℕ → ℕ} (hf : Injective f) {v : ℕ → ℝ} (h : ∀ q, v q ≠ 0 → f q = q) :
    push f v = v := by
  funext q
  by_cases hq : q ∈ Set.range f
  · obtain ⟨p, rfl⟩ := hq
    rw [push_apply hf]
    by_cases hp : v p = 0
    · rw [hp]
      by_contra hne
      exact hne ((congrArg v (hf (h _ fun h0 => hne h0.symm))).trans hp).symm
    · rw [h p hp]
  · rw [push_apply_of_notMem hq]
    by_contra hne
    exact hq ⟨q, h q fun h0 => hne h0.symm⟩

section Push

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {κ : Type*} {e : ℕ → ℕ}

/-- The framed parts of disjoint symmetric doubles, placed in coordinates selected by a map that
keeps the reflected ones, are framed parts of such doubles, in some `ℝ^(r'+1)`. -/
theorem exists_pushed_doubles (he : Injective e) (hfix : ∀ p, p < h → e p = p)
    (D : κ → PBordSimplex r N d K l) (hdisj : Pairwise (onFun Disjoint fun β => (D β).M))
    (hsym : ∀ β, IsSymmetric (D β).M h) {G : κ → Set (GraphInf F E d l)}
    (hD : ∀ β, IsFramedPart (D β) h (G β)) :
    ∃ (r' : ℕ) (τ : κ → PBordSimplex (r' + 1) N d K l),
      Pairwise (onFun Disjoint fun β => (τ β).M) ∧
      ∀ β, (τ β).I = (D β).I ∧ IsSymmetric (τ β).M h ∧
        IsFramedPart (τ β) h (posTriple (push e) '' G β) := by
  let R := (Finset.range r).sup e + 1
  have hR : ∀ q, q < r → e q < R := fun q hq =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.2 hq))
  let A := place e r R
  have hA : ∀ v, extendZero R (A v) = push e (extendZero r v) := extendZero_place he hR
  let P : (Fin R → ℝ) → Fin r → ℝ := readBack e r R
  have hPA : ∀ v, P (A v) = v := fun v => funext fun q => by
    show extendZero R (A v) (e q) = v q
    rw [hA, push_apply he, extendZero, dif_pos q.2]
  have hinj : Injective A := LeftInverse.injective hPA
  choose τ hτI hτM hτV using fun β => exists_push A hinj (D β)
  refine ⟨_, τ, fun β β' hne => ?_, fun β => ⟨hτI β, fun y hy p hp => ?_, ?_⟩⟩
  · show Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    exact Set.disjoint_image_of_injective (fun x x' hxx' => Prod.ext
      (hinj (congrArg (fun z : (Fin R → ℝ) × _ => z.1) hxx'))
      (congrArg (fun z : (Fin R → ℝ) × _ => z.2) hxx')) (hdisj hne)
  · rw [hτM] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨y, hy, hy2, hy1⟩ := (hsym β).exists_update hx (q := (p : ℕ)) hp
    refine ⟨y, hy, Prod.ext (extendZero_injective R ?_) hy2⟩
    show extendZero R (A y.1) = extendZero R (update (A x.1) p (-(A x.1 p)))
    rw [hA, hy1, push_update he, hfix _ hp]
    funext i
    by_cases hi : i = (p : ℕ)
    · subst hi
      have hp' : push e (extendZero r x.1) (e p) = A x.1 p := by
        rw [hfix _ hp, ← hA, extendZero, dif_pos p.2]
      rw [push_apply he] at hp'
      rw [update_self, hp', extendZero, dif_pos p.2]
      exact (update_self p (-(A x.1 p)) (A x.1)).symm
    · rw [update_of_ne hi, ← hA]
      simp only [extendZero]
      split_ifs with hiR
      · exact (update_of_ne (fun h => hi (congrArg Fin.val h)) _ _).symm
      · rfl
  obtain ⟨Φ, hΦ, hlin, hG⟩ := hD β
  have hfst : ∀ (v : Fin r → ℝ) (p : Fin r), (p : ℕ) < h →
      ∃ p' : Fin R, (p' : ℕ) < h ∧ A v p' = v p := fun v p hp => by
    refine ⟨⟨p, (hfix p hp) ▸ hR p p.2⟩, hp, ?_⟩
    exact place_apply_mem he v _ p (hfix p hp)
  have hsnd : ∀ (v : Fin r → ℝ), (∀ p : Fin r, (p : ℕ) < h → 0 ≤ v p) →
      ∀ p : Fin R, (p : ℕ) < h → 0 ≤ A v p := fun v hv p hp => by
    by_cases hpr : (p : ℕ) < r
    · exact (hv ⟨p, hpr⟩ hp).trans_eq (place_apply_mem he v p ⟨p, hpr⟩ (hfix p hp)).symm
    · refine (place_apply_notMem v p fun q hq => hpr ?_).ge
      rw [← hfix _ hp] at hq
      rw [← he hq]
      exact q.2
  have hmem : ∀ q ∈ orthantBundle (τ β).M h,
      (((P q.1.1, q.1.2), (P q.2.1, q.2.2)) : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) ∈
        orthantBundle (D β).M h ∧ A (P q.1.1) = q.1.1 ∧ A (P q.2.1) = q.2.1 := by
    rintro ⟨y, v⟩ ⟨⟨hy, hv⟩, hpos⟩
    rw [hτM] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨u, hu, rfl⟩ := (hτV β x hx v).1 hv
    simp only [hPA]
    refine ⟨⟨⟨hx, hu⟩, fun p hp => ?_⟩, trivial, trivial⟩
    obtain ⟨p', hp', hAp⟩ := hfst x.1 p hp
    exact (hpos p' hp').trans_eq hAp
  let φ : orthantBundle (τ β).M h → orthantBundle (D β).M h := fun q => ⟨_, (hmem q.1 q.2).1⟩
  refine ⟨Φ ∘ φ, hΦ.comp ?_, fun y hy hpos => ?_, ?_⟩
  · have hP : Continuous P := continuous_readBack e r R
    exact Continuous.subtype_mk
      (((hP.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((hP.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))) _
  · have hy' := hy
    rw [hτM] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    obtain ⟨a, f, hf⟩ := hlin x hx fun p hp => by
      obtain ⟨p', hp', hAp⟩ := hfst x.1 p hp
      exact (hpos p' hp').trans_eq hAp
    let T : verticalSpace (τ β).M (A x.1, x.2) ≃ₗ[ℝ] verticalSpace (D β).M x :=
      { toFun := fun v => ⟨(P v.1.1, v.1.2), by
          obtain ⟨u, hu, huv⟩ := (hτV β x hx v.1).1 v.2
          rw [← huv, hPA]
          exact hu⟩
        map_add' := fun v w => Subtype.ext (Prod.ext (readBack_map_add e r R v.1.1 w.1.1) rfl)
        map_smul' := fun t v => Subtype.ext (Prod.ext (readBack_map_smul e r R t v.1.1) rfl)
        invFun := fun u => ⟨(A u.1.1, u.1.2), (hτV β x hx _).2 ⟨u.1, u.2, rfl⟩⟩
        left_inv := fun v => by
          obtain ⟨u, hu, huv⟩ := (hτV β x hx v.1).1 v.2
          refine Subtype.ext (Prod.ext ?_ rfl)
          show A (P v.1.1) = v.1.1
          rw [← huv, hPA]
        right_inv := fun u => Subtype.ext (Prod.ext (hPA _) rfl) }
    refine ⟨a, T.trans f, fun q hq => hf (φ q) ?_⟩
    show ((P q.1.1.1, q.1.1.2) : Total r d l) = x
    rw [hq]
    exact Prod.ext (hPA _) rfl
  · rw [hG]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨⟨(((A q.1.1.1, q.1.1.2)), (A q.1.2.1, q.1.2.2)),
        ⟨(hτM β).symm ▸ ⟨q.1.1, q.2.1.1, rfl⟩, (hτV β _ q.2.1.1 _).2 ⟨q.1.2, q.2.1.2, rfl⟩⟩,
        hsnd _ q.2.2⟩, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext (hA _) rfl) (Prod.ext (hA _) rfl)) ?_
      exact congrArg Φ (Subtype.ext (Prod.ext (Prod.ext (hPA _) rfl) (Prod.ext (hPA _) rfl)))
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨φ q, rfl⟩, ?_⟩
      obtain ⟨-, h1, h2⟩ := hmem q.1 q.2
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
      · exact (hA _).symm.trans (congrArg (extendZero R) h1)
      · exact (hA _).symm.trans (congrArg (extendZero R) h2)

end Push

section Relabel

variable {Z Z' : Type} {a b : ℕ}

/-- A triple with the label `a'` and the value moved by `g`. -/
def relabel (a' : Z') (g : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin b))
    (z : GraphInf (EuclideanSpace ℝ (Fin a)) (Bundle.Trivial Z (EuclideanSpace ℝ (Fin a))) d l) :
    GraphInf (EuclideanSpace ℝ (Fin b)) (Bundle.Trivial Z' (EuclideanSpace ℝ (Fin b))) d l :=
  (z.1, ⟨a', g z.2.snd⟩)

/-- A framed part stays one with another label and moved values. -/
theorem IsFramedPart.relabel [TopologicalSpace Z] [TopologicalSpace Z']
    {σ : PBordSimplex r N d K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin a)) (Bundle.Trivial Z (EuclideanSpace ℝ (Fin a)))
      d l)} (hσ : IsFramedPart σ h G) (a' : Z')
    (g : EuclideanSpace ℝ (Fin a) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin b)) :
    IsFramedPart σ h (Collar.relabel a' g.toLinearMap '' G) := by
  obtain ⟨Φ, hΦ, hlin, rfl⟩ := hσ
  refine ⟨fun q => ⟨a', g (Φ q).snd⟩, ?_, fun x hx hpos => ?_, ?_⟩
  · exact (Bundle.Trivial.isInducing_toProd _ _).continuous_iff.2 (continuous_const.prodMk
      (g.toLinearMap.continuous_of_finiteDimensional.comp ((continuous_snd.comp
        (Bundle.Trivial.isInducing_toProd Z (EuclideanSpace ℝ (Fin a))).continuous).comp hΦ)))
  · obtain ⟨_, f, hf⟩ := hlin x hx hpos
    refine ⟨a', f.trans g, fun q hq => ?_⟩
    show (⟨a', g (Φ q).snd⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin b)) (Bundle.Trivial Z' (EuclideanSpace ℝ (Fin b)))) = _
    rw [hf q hq]
    rfl
  · rw [← Set.range_comp]
    rfl

/-- A family of bordisms read in an equal dimension. -/
theorem exists_eq_dim {N' : ℕ} (e : N = N') (σ : PBordSimplex r N d K l) :
    ∃ τ : PBordSimplex r N' d K l, τ.I = σ.I ∧ τ.M = σ.M := by
  subst e
  exact ⟨σ, rfl, rfl⟩

/-- Being a framed part depends on the family only through its points. -/
theorem IsFramedPart.congr {X F : Type} {E : X → Type}
    [NormedAddCommGroup F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] {N' : ℕ} {σ : PBordSimplex r N d K l}
    {τ : PBordSimplex r N' d K l} (e : τ.M = σ.M) {G : Set (GraphInf F E d l)}
    (hσ : IsFramedPart σ h G) : IsFramedPart τ h G := by
  obtain ⟨_, M, _, _, _, _, _, _⟩ := σ
  obtain ⟨_, M', _, _, _, _, _, _⟩ := τ
  obtain rfl : M' = M := e
  exact hσ

end Relabel

section Free

variable {m μ : ℕ}

/-- **Collared doubles give a bordism with free boundary.**  Disjoint doubles in `ℝ^(r+1)`,
symmetric in the first coordinate, whose framed parts have exact collars, are the doubles of a
tuple of framed bordisms with free boundary. -/
theorem exists_stableFrBdryTuple {I : ∀ i : Fin d, IntSimplex (K i) l}
    (D : Fin μ → PBordSimplex (r + 1) (m + 1) d K l)
    (hdisj : Pairwise (onFun Disjoint fun β => (D β).M))
    {G : Fin μ → Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) d l)}
    (hD : ∀ β, (D β).I = I ∧ IsSymmetric (D β).M 1 ∧ IsFramedPart (D β) 1 (G β))
    (hc : ∀ β, IsCollared I (G β)) :
    ∃ p : StableFrBdryTuple m d μ K l, p.1.1 = (I, G) := by
  have hhalf : ∀ β, ∃ F : halfBundle (D β).M → EuclideanSpace ℝ (Fin (m + 1)),
      Continuous F ∧ IsLinearHalf F ∧ halfGraph F = G β := fun β => by
    obtain ⟨Φ, hΦ, hlin, hG⟩ := (hD β).2.2
    have hfirst : ∀ x : Total (r + 1) d l, 0 ≤ x.1 0 →
        ∀ p : Fin (r + 1), (p : ℕ) < 1 → 0 ≤ x.1 p := fun x hx p hp => by
      obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      exact hx
    let φ : halfBundle (D β).M → orthantBundle (D β).M 1 := fun q =>
      ⟨q.1, q.2.1, hfirst _ q.2.2⟩
    refine ⟨fun q => (Φ (φ q)).snd, (continuous_snd.comp
      (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin (m + 1)))).continuous).comp
        (hΦ.comp (continuous_subtype_val.subtype_mk _)), fun x hx h0 => ?_, ?_⟩
    · obtain ⟨_, f, hf⟩ := hlin x hx (hfirst x h0)
      exact ⟨f, fun q hq => by
        show (Φ (φ q)).snd = _
        rw [hf (φ q) hq]⟩
    · rw [hG]
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨φ q, Prod.ext rfl (TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq rfl))⟩
      · rintro ⟨q, rfl⟩
        exact ⟨⟨q.1, q.2.1, q.2.2 0 Nat.one_pos⟩,
          Prod.ext rfl (TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq rfl))⟩
  choose F hF hlinF hFG using hhalf
  choose τ hτ hτhalf hτtr _hτin using fun β => Test.exists_strSimplex_reflect (D β)
    (fun x hx => (hD β).2.1 x hx 0 Nat.one_pos) (F β) (hF β) (hlinF β)
    (Test.wall_of_isCollared (hlinF β) (show IsCollared (D β).I (halfGraph (F β)) by
      rw [hFG β, (hD β).1]
      exact hc β))
  have hI : ∀ β, (τ β).I = I := fun β =>
    (congrArg PBordSimplex.I (hτ β)).trans (hD β).1
  refine ⟨⟨⟨(I, G), ⟨(I, fun β => (τ β).graphInf), ⟨r + 1, fun β => ⟨τ β, hI β, rfl⟩⟩,
    fun β β' hne => ?_⟩, rfl, fun β => (hD β).1 ▸ hτtr β,
    fun β => ((hτhalf β).trans (hFG β)).symm⟩, fun β z hz h0 => ?_⟩, rfl⟩
  · show Disjoint (GraphInf.support _ _ (τ β).graphInf) (GraphInf.support _ _ (τ β').graphInf)
    simp only [GraphInf.support, StrSimplex.image_graphInf]
    rw [Set.disjoint_image_iff Total.toInf_injective, hτ β, hτ β']
    exact hdisj hne
  · obtain ⟨ε, -, hpos, hε⟩ := hc β
    have hb : z.1.1.2 ∈ boxFamily I := by
      have hz' : z ∈ halfGraph (F β) := (hFG β).symm ▸ hz
      obtain ⟨q, rfl⟩ := hz'
      exact (hD β).1 ▸ (D β).subset_box _ q.2.1.1
    show SignType.sign (frameCoord z (Fin.last m)) = SignType.sign (z.1.2.1 0)
    rw [((hε z hb (h0.symm ▸ hpos _ hb)).1 hz).2.1]

end Free

end CobordismSingularities.Collar
