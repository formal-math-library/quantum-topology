import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Bordism.Higher.Cup
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Tests for the space of bordisms embedded in `ℝ^∞`

The simplices of `HigherBord.PBord n d` are the families of bordisms embedded in `ℝ^r × ℝ^d` for
all sufficiently large `r`, seen in `ℝ^∞ × ℝ^d`, and the spaces of bordisms embedded in
`ℝ^r × ℝ^d` sit in it compatibly with all structure maps; it is their colimit along the
inclusions `ℝ^r ⊂ ℝ^(r+1)`.  Examples: the point at the origin,
which is a bordism of dimension zero only; the boxes; the cup, a `1`-morphism from the empty set
to two arcs; a path from an interval to a longer one.  Every member of a family is an object.
With more box directions than dimensions the objects are empty; a family of positive dimension
is never a single point.  Non-example: a point with infinitely many non-zero coordinates.
-/

namespace HigherBord

namespace PBordSanity

open CategoryTheory Opposite Simplicial

variable {n d : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-! ### The simplices -/

/-- A family of bordisms embedded in `ℝ^r × ℝ^d` is a simplex of the space of bordisms embedded
in `ℝ^∞ × ℝ^d`: its intervals, and the image of its manifold under extension by zero. -/
theorem exists_of_pBordSimplex {r : ℕ}
    (σ : PBordSimplex r n d (fun i => (K.unop i).len) L.unop.len) :
    ∃ p : ((PBord n d).obj K).obj L,
      PBord.intervals p = σ.I ∧ PBord.total p = Total.toInf '' σ.M :=
  ⟨⟨(σ.I, Total.toInf '' σ.M), r, σ, rfl, rfl⟩, rfl, rfl⟩

/-- Every simplex is a family of bordisms embedded in `ℝ^r × ℝ^d` for all sufficiently large
`r`: the space is the union of an increasing chain. -/
theorem exists_pBordSimplex (p : ((PBord n d).obj K).obj L) :
    ∃ r₀, ∀ r ≥ r₀, ∃ σ : PBordSimplex r n d (fun i => (K.unop i).len) L.unop.len,
      σ.I = PBord.intervals p ∧ Total.toInf '' σ.M = PBord.total p := by
  obtain ⟨r₀, σ, hI, hM⟩ := p.2
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨τ, hτI, hτM⟩ := σ.exists_toInf_image_eq hr
  exact ⟨τ, hτI.trans hI, hτM.trans hM⟩

/-- A simplex is determined by its intervals and its total space in `ℝ^∞ × ℝ^d × |Δ^l|_e`; the
number `r` of coordinates used is not part of it. -/
theorem eq_of_total_eq (p q : ((PBord n d).obj K).obj L)
    (hI : PBord.intervals p = PBord.intervals q) (hM : PBord.total p = PBord.total q) : p = q :=
  PBord.ext hI hM

/-- The total space of a simplex lies in a finite-dimensional subspace `ℝ^r` of `ℝ^∞`. -/
theorem exists_forall_eq_zero (p : ((PBord n d).obj K).obj L) :
    ∃ r, ∀ x ∈ PBord.total p, ∀ i ≥ r, x.1 i = 0 := by
  obtain ⟨r, σ, -, hM⟩ := p.2
  refine ⟨r, fun x hx i hi => ?_⟩
  obtain ⟨y, -, rfl⟩ : x ∈ Total.toInf '' σ.M := hM ▸ hx
  exact dif_neg (not_lt.2 hi)

/-- The total space of a simplex lies over the family of boxes spanned by its intervals. -/
theorem subset_box (p : ((PBord n d).obj K).obj L) :
    ∀ x ∈ PBord.total p, x.2 ∈ boxFamily (PBord.intervals p) := by
  obtain ⟨r, σ, hI, hM⟩ := p.2
  intro x hx
  obtain ⟨y, hy, rfl⟩ : x ∈ Total.toInf '' σ.M := hM ▸ hx
  have hI' : σ.I = PBord.intervals p := hI
  exact hI' ▸ σ.subset_box y hy

/-- The spaces of bordisms embedded in `ℝ^r × ℝ^d` map to the space of bordisms embedded in
`ℝ^∞ × ℝ^d`, compatibly with all structure maps, by extension by zero, and the map is injective
on simplices. -/
theorem exists_natTrans_pBordV (r n d : ℕ) :
    ∃ φ : PBordV r n d ⟶ PBord n d, ∀ (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ),
      (∀ σ : ((PBordV r n d).obj K).obj L,
        PBord.intervals ((φ.app K).app L σ) = σ.I ∧
          PBord.total ((φ.app K).app L σ) = Total.toInf '' σ.M) ∧
      Function.Injective ((φ.app K).app L) := by
  refine ⟨{ app := fun K =>
              { app := fun L => TypeCat.ofHom fun σ =>
                  ⟨(σ.I, Total.toInf '' σ.M), r, σ, rfl, rfl⟩
                naturality := fun L L' f => by
                  ext σ : 3
                  exact Subtype.ext (Prod.ext rfl
                    (Total.toInf_image_preimage_map f.unop.toOrderHom σ.M)) }
            naturality := fun K K' g => by
              ext L σ : 4
              exact Subtype.ext (Prod.ext rfl (Total.toInf_image_inter σ.M _)) },
    fun K L => ⟨fun σ => ⟨rfl, rfl⟩, fun σ τ h => ?_⟩⟩
  have h' : ((σ.I, Total.toInf '' σ.M) : _ × Set (TotalInf d L.unop.len)) =
      (τ.I, Total.toInf '' τ.M) := congrArg Subtype.val h
  have hinj : Function.Injective (Total.toInf (r := r) (d := d) (l := L.unop.len)) :=
    fun x y hxy => Prod.ext (extendZero_injective r (congrArg Prod.fst hxy))
      (show x.toInf.2 = y.toInf.2 from congrArg Prod.snd hxy)
  exact PBordSimplex.ext (congrArg Prod.fst h')
    (Set.image_injective.2 hinj (congrArg Prod.snd h'))

/-- The space of bordisms embedded in `ℝ^∞ × ℝ^d` is the colimit of the sequence of the spaces
of bordisms embedded in `ℝ^r × ℝ^d`: with the maps `φ r` that extend by zero, it has the
universal property of the colimit of the sequence of the inclusions `s r` induced by
`ℝ^r ⊂ ℝ^(r+1)`. -/
theorem existsUnique_desc (n d : ℕ) :
    ∃ (s : ∀ r, PBordV r n d ⟶ PBordV (r + 1) n d) (φ : ∀ r, PBordV r n d ⟶ PBord n d),
      (∀ r K L (σ : ((PBordV r n d).obj K).obj L),
        (((s r).app K).app L σ).I = σ.I ∧
          (((s r).app K).app L σ).M =
            {x | (fun i => x.1 i.castSucc, x.2) ∈ σ.M ∧ x.1 (Fin.last r) = 0}) ∧
      (∀ r K L (σ : ((PBordV r n d).obj K).obj L),
        PBord.intervals (((φ r).app K).app L σ) = σ.I ∧
          PBord.total (((φ r).app K).app L σ) = Total.toInf '' σ.M) ∧
      (∀ r, s r ≫ φ (r + 1) = φ r) ∧
      ∀ (Y : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (f : ∀ r, PBordV r n d ⟶ Y),
        (∀ r, s r ≫ f (r + 1) = f r) → ∃! g : PBord n d ⟶ Y, ∀ r, φ r ≫ g = f r := by
  let s : ∀ r, PBordV r n d ⟶ PBordV (r + 1) n d := fun r =>
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun σ => PBordSimplex.stabilize σ
          naturality := fun L L' m => by
            ext σ : 3
            exact PBordSimplex.ext rfl rfl }
      naturality := fun K K' g => by
        ext L σ : 4
        exact PBordSimplex.ext rfl (Set.ext fun x =>
          ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩) }
  let φ : ∀ r, PBordV r n d ⟶ PBord n d := fun r =>
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun σ => ⟨(σ.I, Total.toInf '' σ.M), r, σ, rfl, rfl⟩
          naturality := fun L L' m => by
            ext σ : 3
            exact Subtype.ext (Prod.ext rfl
              (Total.toInf_image_preimage_map m.unop.toOrderHom σ.M)) }
      naturality := fun K K' g => by
        ext L σ : 4
        exact Subtype.ext (Prod.ext rfl (Total.toInf_image_inter σ.M _)) }
  have hsφ : ∀ r, s r ≫ φ (r + 1) = φ r := fun r => by
    ext K L σ : 6
    exact Subtype.ext (Prod.ext rfl (PBordSimplex.toInf_image_stabilize σ))
  refine ⟨s, φ, fun r K L σ => ⟨rfl, rfl⟩, fun r K L σ => ⟨rfl, rfl⟩, hsφ, fun Y f hf => ?_⟩
  have hcomp : ∀ {X Y Z : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (a : X ⟶ Y) (b : Y ⟶ Z)
      (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) (x : (X.obj K).obj L),
      ((a ≫ b).app K).app L x = (b.app K).app L ((a.app K).app L x) := fun _ _ _ _ _ => rfl
  have hinj : ∀ r K L, Function.Injective (((φ r).app K).app L) := by
    intro r K L σ τ h
    have h' : ((σ.I, Total.toInf '' σ.M) : _ × Set (TotalInf d L.unop.len)) =
        (τ.I, Total.toInf '' τ.M) := congrArg Subtype.val h
    exact PBordSimplex.ext (congrArg Prod.fst h')
      (Set.image_injective.2 Total.toInf_injective (congrArg Prod.snd h'))
  have hsurj : ∀ K L (p : ((PBord n d).obj K).obj L),
      ∃ r, ∃ σ : ((PBordV r n d).obj K).obj L, ((φ r).app K).app L σ = p := fun K L p => by
    obtain ⟨r, σ, hI, hM⟩ := p.2
    exact ⟨r, σ, Subtype.ext (Prod.ext hI hM)⟩
  have hlift : ∀ r K L (σ : ((PBordV r n d).obj K).obj L) r', r ≤ r' →
      ∃ τ : ((PBordV r' n d).obj K).obj L,
        ((φ r').app K).app L τ = ((φ r).app K).app L σ ∧
          ((f r').app K).app L τ = ((f r).app K).app L σ := by
    intro r K L σ r' h
    induction r', h using Nat.le_induction with
    | base => exact ⟨σ, rfl, rfl⟩
    | succ r' _ ih =>
      obtain ⟨τ, h1, h2⟩ := ih
      refine ⟨((s r').app K).app L τ, ?_, ?_⟩
      · rw [← h1, ← hcomp, hsφ r']
      · rw [← h2, ← hcomp, hf r']
  choose rr ss hss using hsurj
  let gfun : ∀ K L, ((PBord n d).obj K).obj L → (Y.obj K).obj L :=
    fun K L p => ((f (rr K L p)).app K).app L (ss K L p)
  have hg : ∀ r K L (σ : ((PBordV r n d).obj K).obj L),
      gfun K L (((φ r).app K).app L σ) = ((f r).app K).app L σ := by
    intro r K L σ
    obtain ⟨τ, h1, h2⟩ := hlift r K L σ (max r (rr K L (((φ r).app K).app L σ)))
      (le_max_left _ _)
    obtain ⟨τ₀, h3, h4⟩ := hlift (rr K L (((φ r).app K).app L σ)) K L
      (ss K L (((φ r).app K).app L σ)) (max r (rr K L (((φ r).app K).app L σ)))
      (le_max_right _ _)
    have hτ : τ = τ₀ := hinj _ K L (h1.trans ((hss K L _).symm.trans h3.symm))
    exact h4.symm.trans ((congrArg _ hτ.symm).trans h2)
  have hnatL : ∀ K L L' (m : L ⟶ L') (p : ((PBord n d).obj K).obj L),
      gfun K L' (((PBord n d).obj K).map m p) = (Y.obj K).map m (gfun K L p) := by
    intro K L L' m p
    rw [← hss K L p]
    have e1 : ((PBord n d).obj K).map m (((φ (rr K L p)).app K).app L (ss K L p)) =
        ((φ (rr K L p)).app K).app L' (((PBordV (rr K L p) n d).obj K).map m (ss K L p)) :=
      (ConcreteCategory.congr_hom (((φ (rr K L p)).app K).naturality m) (ss K L p)).symm
    have e2 : (Y.obj K).map m (((f (rr K L p)).app K).app L (ss K L p)) =
        ((f (rr K L p)).app K).app L' (((PBordV (rr K L p) n d).obj K).map m (ss K L p)) :=
      (ConcreteCategory.congr_hom (((f (rr K L p)).app K).naturality m) (ss K L p)).symm
    rw [e1, hg, hg, e2]
  have hnatK : ∀ K K' (g : K ⟶ K') L (p : ((PBord n d).obj K).obj L),
      gfun K' L (((PBord n d).map g).app L p) = ((Y.map g).app L) (gfun K L p) := by
    intro K K' g L p
    rw [← hss K L p]
    have e1 : ((PBord n d).map g).app L (((φ (rr K L p)).app K).app L (ss K L p)) =
        ((φ (rr K L p)).app K').app L (((PBordV (rr K L p) n d).map g).app L (ss K L p)) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((φ (rr K L p)).naturality g) L) (ss K L p)).symm
    have e2 : (Y.map g).app L (((f (rr K L p)).app K).app L (ss K L p)) =
        ((f (rr K L p)).app K').app L (((PBordV (rr K L p) n d).map g).app L (ss K L p)) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((f (rr K L p)).naturality g) L) (ss K L p)).symm
    rw [e1, hg, hg, e2]
  let g : PBord n d ⟶ Y :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (gfun K L)
          naturality := fun L L' m => by
            ext p : 3
            exact hnatL K L L' m p }
      naturality := fun K K' g => by
        ext L p : 4
        exact hnatK K K' g L p }
  refine ⟨g, fun r => ?_, fun g' hg' => ?_⟩
  · ext K L σ : 6
    exact hg r K L σ
  · ext K L p : 6
    rw [← hss K L p]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (hg' (rr K L p)) K) L) (ss K L p)).trans
        (hg _ K L _).symm

/-- In Mathlib's terms: the space of bordisms embedded in `ℝ^∞ × ℝ^d` is a colimit of the
sequence of the spaces of bordisms embedded in `ℝ^r × ℝ^d` along the inclusions induced by
`ℝ^r ⊂ ℝ^(r+1)`. -/
theorem exists_isColimit (n d : ℕ) :
    ∃ (s : ∀ r, PBordV r n d ⟶ PBordV (r + 1) n d) (c : Limits.Cocone (Functor.ofSequence s)),
      (∀ r K L (σ : ((PBordV r n d).obj K).obj L),
        (((s r).app K).app L σ).I = σ.I ∧
          (((s r).app K).app L σ).M =
            {x | (fun i => x.1 i.castSucc, x.2) ∈ σ.M ∧ x.1 (Fin.last r) = 0}) ∧
      c.pt = PBord n d ∧ Nonempty (Limits.IsColimit c) := by
  obtain ⟨s, φ, hs, -, hsφ, huniv⟩ := existsUnique_desc n d
  let c : Limits.Cocone (Functor.ofSequence s) :=
    { pt := PBord n d
      ι := NatTrans.ofSequence (fun r => φ r) (fun r => by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (hsφ r).trans (Category.comp_id _).symm) }
  refine ⟨s, c, hs, rfl, ⟨Limits.IsColimit.ofExistsUnique fun c' => ?_⟩⟩
  have hc' : ∀ r, s r ≫ c'.ι.app (r + 1) = c'.ι.app r := fun r => by
    rw [← Functor.ofSequence_map_homOfLE_succ s r]
    exact c'.w (homOfLE (Nat.le_add_right r 1))
  exact huniv c'.pt (fun r => c'.ι.app r) hc'

/-! ### Examples -/

/-- The boxes: for any intervals, the family of open boxes that they span, placed at the origin
of `ℝ^∞`, is a family of `d`-dimensional bordisms in `ℝ^∞ × ℝ^d`. -/
theorem exists_box (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    ∃ p : ((PBord d d).obj K).obj L,
      PBord.intervals p = I ∧ PBord.total p = {x | x.1 = 0 ∧ x.2 ∈ boxFamily I} := by
  refine ⟨⟨(I, Total.toInf '' (PBordSimplex.box I).M), 0, PBordSimplex.box I, rfl, rfl⟩,
    rfl, ?_⟩
  have hz : ∀ v : Fin 0 → ℝ, extendZero 0 v = 0 := fun v => funext fun i => by simp [extendZero]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hz y.1, hy⟩
  · rintro ⟨h0, hx⟩
    exact ⟨(0, x.2), hx, Prod.ext ((hz 0).trans h0.symm) rfl⟩

/-- The point at the origin of `ℝ^∞` is an object of the space of `n`-dimensional bordisms with
no box directions exactly when `n = 0`. -/
theorem exists_point_iff (n : ℕ) (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    (∃ p : ((PBord n 0).obj K).obj (op ⦋0⦌), PBord.total p = {x | x.1 = 0}) ↔ n = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨r, σ, -, hM⟩ := p.2
    replace hM : Total.toInf '' σ.M = {x | x.1 = 0} := hM.trans hp
    have hzero : ∀ x ∈ σ.M, x = (0, 0, ExtSimplex.vertex 0) := by
      intro x hx
      have h0 : extendZero r x.1 = 0 := hM.subset ⟨x, hx, rfl⟩
      have h1 : x.1 = 0 := extendZero_injective r
        (h0.trans (funext fun i => by simp [extendZero]).symm)
      exact Prod.ext h1 (Subsingleton.elim _ _)
    have hmem : ((0, 0, ExtSimplex.vertex 0) : Total r 0 0) ∈ σ.M := by
      have h0 : ((0, 0, ExtSimplex.vertex 0) : TotalInf 0 0) ∈ Total.toInf '' σ.M :=
        hM.symm ▸ rfl
      obtain ⟨y, hy, -⟩ := h0
      exact hzero y hy ▸ hy
    have hsub : σ.M.Subsingleton := fun x hx y hy => (hzero x hx).trans (hzero y hy).symm
    have h := (σ.submersion _ hmem).eq_zero_of_subsingleton (hsub.image _) ⟨_, hmem, rfl⟩
    exact Nat.eq_zero_of_add_eq_zero_right h
  · rintro rfl
    obtain ⟨p, -, hp⟩ := exists_box (K := K) (L := op ⦋0⦌) fun i => i.elim0
    refine ⟨p, hp.trans ?_⟩
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩

/-- The cup, the arc `t = 1/2 + 2 v^2`, `t < 1` in the plane spanned by the first coordinate of
`ℝ^∞` and the box direction, with the intervals `[0, 1/4] ≤ [3/4, 1]`, is a `1`-morphism of the
space of `1`-dimensional bordisms; its source is empty and its target is the part of the cup
above the level `3/4`, two arcs. -/
theorem exists_cup :
    ∃ p : ((PBord 1 1).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      PBord.total p =
        {x | x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1 ∧ ∀ i ≥ 1, x.1 i = 0} ∧
      PBord.total (((PBord 1 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app (op ⦋0⦌) p) = ∅ ∧
      PBord.total (((PBord 1 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app (op ⦋0⦌) p) =
          {x | x ∈ PBord.total p ∧ 3 / 4 < x.2.1 0} := by
  have hset : Total.toInf '' cupSet = {x : TotalInf 1 0 |
      x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1 ∧ ∀ i ≥ 1, x.1 i = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, hy.2, fun i hi => dif_neg (not_lt.2 hi)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(fun _ => x.1 0, x.2), ⟨h1, h2⟩, Prod.ext (funext fun i => ?_) rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rfl
      · exact (dif_neg (not_lt.2 hi)).trans (h3 i hi).symm
  refine ⟨⟨(fun _ => cupIntervals, Total.toInf '' cupSet), 1, PBordSimplex.cup, rfl, rfl⟩,
    hset, ?_, ?_⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨y, hy, rfl⟩, hbox⟩
    have h1 : y.2.1 0 = 1 / 2 + 2 * y.1 0 ^ 2 := hy.1
    have h2 : y.2.1 0 < 1 / 4 := (hbox 0).2
    nlinarith [sq_nonneg (y.1 0)]
  · ext x
    constructor
    · rintro ⟨hx, hbox⟩
      exact ⟨hx, (hbox 0).1⟩
    · rintro ⟨hx, h34⟩
      refine ⟨hx, fun i => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Fin.fin_one_eq_zero i]
      exact ⟨h34, hy.2⟩

/-! ### Structure maps -/

/-- The simplicial structure maps send boxes to boxes: the box spanned by the selected
intervals. -/
theorem map_box {K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K') (p : ((PBord d d).obj K).obj L)
    (hp : PBord.total p = {x | x.1 = 0 ∧ x.2 ∈ boxFamily (PBord.intervals p)}) :
    PBord.intervals (((PBord d d).map g).app L p) =
        (fun i => (PBord.intervals p i).reindex (g.unop i).toOrderHom) ∧
      PBord.total (((PBord d d).map g).app L p) = {x | x.1 = 0 ∧
        x.2 ∈ boxFamily fun i => (PBord.intervals p i).reindex (g.unop i).toOrderHom} := by
  refine ⟨rfl, ?_⟩
  change PBord.total p ∩
    Prod.snd ⁻¹' boxFamily (fun i => (PBord.intervals p i).reindex (g.unop i).toOrderHom) = _
  rw [hp]
  ext x
  constructor
  · rintro ⟨⟨h0, -⟩, hx⟩
    exact ⟨h0, hx⟩
  · rintro ⟨h0, hx⟩
    exact ⟨⟨h0, boxFamily_reindex_subset (PBord.intervals p) _ hx⟩, hx⟩

/-- The `j`-th vertex of an `l`-simplex is the member of the family over the `j`-th vertex of
the extended simplex. -/
theorem map_const {l : ℕ} (p : ((PBord n d).obj K).obj (op ⦋l⦌)) (j : Fin (l + 1)) :
    PBord.total (((PBord n d).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op p) =
      {y | (y.1, y.2.1, ExtSimplex.vertex j) ∈ PBord.total p} := by
  ext y
  change (y.1, y.2.1, ExtSimplex.map _ y.2.2) ∈ PBord.total p ↔ _
  rw [Subsingleton.elim y.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
  rfl

/-- A path: the intervals `(0, 1 + s^2)` at the origin of `ℝ^∞`, `s` the second coordinate of
the extended `1`-simplex, form a `1`-simplex of the space of `1`-dimensional bordisms, a path
from the interval `(0, 1)` to the interval `(0, 2)`: a bordism and the same bordism with a piece
of its end cut off are joined by a path. -/
theorem exists_path :
    ∃ p : ((PBord 1 1).obj (op fun _ => ⦋0⦌)).obj (op ⦋1⦌),
      PBord.total (((PBord 1 1).obj (op fun _ => ⦋0⦌)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op p) =
          {y | y.1 = 0 ∧ 0 < y.2.1 0 ∧ y.2.1 0 < 1} ∧
      PBord.total (((PBord 1 1).obj (op fun _ => ⦋0⦌)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op p) =
          {y | y.1 = 0 ∧ 0 < y.2.1 0 ∧ y.2.1 0 < 2} := by
  let I : ∀ _ : Fin 1, IntSimplex 0 1 := fun _ =>
    { a := fun _ _ => 0
      b := fun _ s => 1 + s.1 1 * s.1 1
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => (ExtSimplex.isSmooth_const 1).add
        ((ExtSimplex.isSmooth_coord 1).mul (ExtSimplex.isSmooth_coord 1))
      lt := fun _ s => by nlinarith [mul_self_nonneg (s.1 1)]
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl }
  obtain ⟨p, -, hp⟩ := exists_box (K := op fun _ => ⦋0⦌) (L := op ⦋1⦌) I
  have hmem : ∀ (j : Fin 2) (y : TotalInf 1 0),
      (y.1, y.2.1, ExtSimplex.vertex j) ∈ PBord.total p ↔
        y.1 = 0 ∧ 0 < y.2.1 0 ∧
          y.2.1 0 < 1 + (ExtSimplex.vertex j).1 1 * (ExtSimplex.vertex j).1 1 := by
    intro j y
    rw [hp]
    exact ⟨fun h => ⟨h.1, h.2 0⟩, fun h => ⟨h.1, fun i => by rw [Fin.fin_one_eq_zero i]; exact h.2⟩⟩
  refine ⟨p, (map_const p 0).trans ?_, (map_const p 1).trans ?_⟩
  · ext y
    rw [Set.mem_ofPred_eq, hmem]
    simp [ExtSimplex.vertex]
  · ext y
    rw [Set.mem_ofPred_eq, hmem]
    simp only [ExtSimplex.vertex, Pi.single_eq_same, mul_one, Set.mem_ofPred_eq]
    norm_num

/-- The member of a family over any point `s` of the extended simplex is an object, with the
intervals at `s`. -/
theorem exists_fibre (p : ((PBord n d).obj K).obj L) (s : ExtSimplex L.unop.len) :
    ∃ q : ((PBord n d).obj K).obj (op ⦋0⦌),
      (∀ i j t, (PBord.intervals q i).a j t = (PBord.intervals p i).a j s ∧
        (PBord.intervals q i).b j t = (PBord.intervals p i).b j s) ∧
        PBord.total q = {y | (y.1, y.2.1, s) ∈ PBord.total p} := by
  obtain ⟨r, σ, hI, hM⟩ := p.2
  have hI' : σ.I = PBord.intervals p := hI
  have hM' : Total.toInf '' σ.M = PBord.total p := hM
  obtain ⟨τ, hτI, hτM⟩ := σ.exists_fibre s
  refine ⟨⟨(τ.I, Total.toInf '' τ.M), r, τ, rfl, rfl⟩, fun i j t => ?_, ?_⟩
  · rw [← hI']
    exact hτI i j t
  · change Total.toInf '' τ.M = _
    rw [hτM, ← hM']
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.1, x.2.1, s), hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      have h1 : extendZero r x.1 = y.1 := congrArg Prod.fst hxy
      have h2 : x.2.1 = y.2.1 := congrArg (fun z => z.2.1) hxy
      have h3 : x.2.2 = s := congrArg (fun z => z.2.2) hxy
      refine ⟨(x.1, x.2.1, y.2.2), ?_, Prod.ext h1 (Prod.ext h2 rfl)⟩
      change (x.1, x.2.1, s) ∈ σ.M
      rw [← h3]
      exact hx

/-! ### The strict Segal condition -/

/-- Gluing, the strict Segal condition in one cutting direction: two families of composable
bordisms, with `p + 1` and with `q + 1` intervals, the last interval of the first being the first
interval of the second and the two manifolds agreeing over it, are the front and the back part
of exactly one family with `p + q + 1` intervals. -/
theorem existsUnique_glue (p q : ℕ) (x₁ : ((PBord n 1).obj (op fun _ => ⦋p⦌)).obj L)
    (x₂ : ((PBord n 1).obj (op fun _ => ⦋q⦌)).obj L)
    (h : ((PBord n 1).map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p) :
          op (fun _ : Fin 1 => ⦋p⦌) ⟶ op fun _ => ⦋0⦌)).app L x₁ =
        ((PBord n 1).map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 :
          op (fun _ : Fin 1 => ⦋q⦌) ⟶ op fun _ => ⦋0⦌)).app L x₂) :
    ∃! x : ((PBord n 1).obj (op fun _ => ⦋p + q⦌)).obj L,
      ((PBord n 1).map
          (Quiver.Hom.op fun _ => SimplexCategory.subinterval 0 p (by omega) :
            op (fun _ : Fin 1 => ⦋p + q⦌) ⟶ op fun _ => ⦋p⦌)).app L x = x₁ ∧
        ((PBord n 1).map (Quiver.Hom.op fun _ => SimplexCategory.subinterval p q le_rfl :
            op (fun _ : Fin 1 => ⦋p + q⦌) ⟶ op fun _ => ⦋q⦌)).app L x = x₂ := by
  let c₁ : Fin (0 + 1) →o Fin (p + 1) := (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).toOrderHom
  let c₂ : Fin (0 + 1) →o Fin (q + 1) := (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).toOrderHom
  let g₁ : Fin (p + 1) →o Fin (p + q + 1) :=
    (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).toOrderHom
  let g₂ : Fin (q + 1) →o Fin (p + q + 1) :=
    (SimplexCategory.subinterval (n := p + q) p q le_rfl).toOrderHom
  have hg₁ : ∀ j, (g₁ j : ℕ) = j := fun _ => rfl
  have hg₂ : ∀ j, (g₂ j : ℕ) = j + p := fun _ => rfl
  obtain ⟨r₁, σ₁, hI₁, hM₁⟩ := x₁.2
  obtain ⟨r₂, σ₂, hI₂, hM₂⟩ := x₂.2
  obtain ⟨τ₁, hτI₁, hτM₁⟩ := σ₁.exists_toInf_image_eq (le_max_left r₁ r₂)
  obtain ⟨τ₂, hτI₂, hτM₂⟩ := σ₂.exists_toInf_image_eq (le_max_right r₁ r₂)
  have e₁I : τ₁.I = x₁.1.1 := hτI₁.trans hI₁
  have e₁M : Total.toInf '' τ₁.M = x₁.1.2 := hτM₁.trans hM₁
  have e₂I : τ₂.I = x₂.1.1 := hτI₂.trans hI₂
  have e₂M : Total.toInf '' τ₂.M = x₂.1.2 := hτM₂.trans hM₂
  have hI : (fun i => (x₁.1.1 i).reindex c₁) = fun i => (x₂.1.1 i).reindex c₂ :=
    congrArg (fun y => y.1.1) h
  have hM : x₁.1.2 ∩ Prod.snd ⁻¹' boxFamily (fun i => (x₁.1.1 i).reindex c₁) =
      x₂.1.2 ∩ Prod.snd ⁻¹' boxFamily (fun i => (x₂.1.1 i).reindex c₂) :=
    congrArg (fun y => y.1.2) h
  have hI' : (fun i => (τ₁.I i).reindex c₁) = fun i => (τ₂.I i).reindex c₂ := by
    rw [e₁I, e₂I]
    exact hI
  have hM' : τ₁.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (τ₁.I i).reindex c₁) =
      τ₂.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (τ₂.I i).reindex c₂) := by
    apply Set.image_injective.2 (Total.toInf_injective (r := max r₁ r₂))
    rw [Total.toInf_image_inter, Total.toInf_image_inter, e₁M, e₂M, e₁I, e₂I]
    exact hM
  obtain ⟨σ, ⟨⟨hf, hfM⟩, ⟨hb, hbM⟩⟩, -⟩ := PBordSimplex.existsUnique_glue c₁ c₂ g₁ g₂
    rfl rfl hg₁ hg₂ τ₁ τ₂ hI' hM'
  have key : ∀ z : ((PBord n 1).obj (op fun _ => ⦋p + q⦌)).obj L,
      z.1.2 ∩ Prod.snd ⁻¹' boxFamily (fun i => (z.1.1 i).reindex g₁) = x₁.1.2 →
      z.1.2 ∩ Prod.snd ⁻¹' boxFamily (fun i => (z.1.1 i).reindex g₂) = x₂.1.2 →
      z.1.2 = x₁.1.2 ∪ x₂.1.2 := by
    intro z hz₁ hz₂
    ext w
    constructor
    · intro hw
      rcases boxFamily_subset_union_reindex z.1.1 g₁ g₂ hg₁ hg₂ (subset_box z w hw) with hb | hb
      · exact Or.inl (hz₁.subset ⟨hw, hb⟩)
      · exact Or.inr (hz₂.subset ⟨hw, hb⟩)
    · rintro (hw | hw)
      · exact (hz₁.symm.subset hw).1
      · exact (hz₂.symm.subset hw).1
  have hxM₁ : Total.toInf '' σ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ.I i).reindex g₁) =
      x₁.1.2 := by
    rw [← Total.toInf_image_inter, hfM, e₁M]
  have hxM₂ : Total.toInf '' σ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ.I i).reindex g₂) =
      x₂.1.2 := by
    rw [← Total.toInf_image_inter, hbM, e₂M]
  refine ⟨⟨(σ.I, Total.toInf '' σ.M), _, σ, rfl, rfl⟩,
    ⟨Subtype.ext (Prod.ext (hf.trans e₁I) hxM₁), Subtype.ext (Prod.ext (hb.trans e₂I) hxM₂)⟩, ?_⟩
  rintro y ⟨hy₁, hy₂⟩
  have hyI₁ : (fun i => (y.1.1 i).reindex g₁) = x₁.1.1 := congrArg (fun z => z.1.1) hy₁
  have hyI₂ : (fun i => (y.1.1 i).reindex g₂) = x₂.1.1 := congrArg (fun z => z.1.1) hy₂
  refine Subtype.ext (Prod.ext (funext fun i => ?_) ?_)
  · exact IntSimplex.eq_of_reindex_eq _ _ g₁ g₂ hg₁ hg₂
      ((congrFun hyI₁ i).trans (congrFun (hf.trans e₁I) i).symm)
      ((congrFun hyI₂ i).trans (congrFun (hb.trans e₂I) i).symm)
  · exact (key y (congrArg (fun z => z.1.2) hy₁) (congrArg (fun z => z.1.2) hy₂)).trans
      (key ⟨(σ.I, Total.toInf '' σ.M), _, σ, rfl, rfl⟩ hxM₁ hxM₂).symm

/-! ### Dimension -/

/-- The objects, and all simplices with one interval in each direction, of the space of
`n`-dimensional bordisms in `d > n` box directions are empty. -/
theorem total_eq_empty_of_lt (p : ((PBord n d).obj (op fun _ => ⦋0⦌)).obj L) (h : n < d) :
    PBord.total p = ∅ := by
  obtain ⟨r, σ, -, hM⟩ := p.2
  have hM' : Total.toInf '' σ.M = PBord.total p := hM
  rw [← hM', σ.eq_empty_of_lt h, Set.image_empty]

/-- The same with one interval in a single direction `i` such that more than `n` directions come
from `i` on, whatever the intervals in the other directions. -/
theorem total_eq_empty_of_lt_of_len_eq_zero (p : ((PBord n d).obj K).obj L) (i : Fin d)
    (h : n + i < d) (hK : (K.unop i).len = 0) : PBord.total p = ∅ := by
  obtain ⟨r, σ, -, hM⟩ := p.2
  have hM' : Total.toInf '' σ.M = PBord.total p := hM
  rw [← hM', σ.eq_empty_of_lt_of_eq_zero i h hK, Set.image_empty]

/-- In `d > n` box directions, the simplices with one interval in each direction are the
families of intervals, each with the empty manifold: this level is the space of intervals. -/
theorem bijective_intervals_of_lt (h : n < d) :
    Function.Bijective
      (fun p : ((PBord n d).obj (op fun _ => ⦋0⦌)).obj L => PBord.intervals p) := by
  refine ⟨fun p q hI => PBord.ext hI ?_, fun I => ?_⟩
  · rw [total_eq_empty_of_lt p h, total_eq_empty_of_lt q h]
  · exact ⟨⟨(I, Total.toInf '' (PBordSimplex.empty 0 n I).M), 0, PBordSimplex.empty 0 n I,
      rfl, rfl⟩, rfl⟩

/-- A family of bordisms of positive dimension is not a single point: if the total space of a
simplex of the space of `n`-dimensional bordisms, `n > 0`, has at most one point, it is empty. -/
theorem total_eq_empty_of_subsingleton (p : ((PBord n d).obj K).obj L) (hn : 0 < n)
    (h : (PBord.total p).Subsingleton) : PBord.total p = ∅ := by
  obtain ⟨r, σ, -, hM⟩ := p.2
  have hM' : Total.toInf '' σ.M = PBord.total p := hM
  rw [← hM'] at h ⊢
  have h1 : σ.M.Subsingleton := Total.toInf_injective.subsingleton_image_iff.1 h
  refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun x hx => ?_)
  have h2 := (σ.submersion x hx).eq_zero_of_subsingleton (h1.image _) ⟨x, hx, rfl⟩
  omega

/-! ### Non-examples -/

/-- A point of `ℝ^∞` all of whose coordinates are one is not an object of the space of
bordisms: it lies in no finite-dimensional subspace `ℝ^r`. -/
theorem not_exists_const_one (n : ℕ) (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    ¬ ∃ p : ((PBord n 0).obj K).obj (op ⦋0⦌), PBord.total p = {x | ∀ i, x.1 i = 1} := by
  rintro ⟨p, hp⟩
  obtain ⟨r, hr⟩ := exists_forall_eq_zero p
  have hmem : ((fun _ => 1, 0, ExtSimplex.vertex 0) : TotalInf 0 0) ∈ PBord.total p := by
    rw [hp]
    exact fun _ => rfl
  exact one_ne_zero (hr _ hmem r le_rfl)

end PBordSanity

end HigherBord
