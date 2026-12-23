import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareCalculus

/-!
# Invertibility of the companion square of a composite

In a calculus of squares let `f : x → y` and `g : y → x` be vertical arrows with composite the
identity, each with a companion: squares `p`, `p'` between `h₁` and identities, `q`, `q'` between
`h₂` and identities, the pastings of each pair being invertible.  If some composite of `h₁` and
`h₂` is isomorphic to the identity of `x` by a globular isomorphism, then every pasting of `p`,
`g` and `q` is invertible: it has a one-sided inverse, and the endomorphisms of an identity
commute.

## Main results

* `HigherCat.PointedMorita.SquareCalculus.HasUnitComposite`: some composite of two edges is the
  identity up to a globular isomorphism; then every composite is.
* `HigherCat.PointedMorita.SquareCalculus.exists_isIso_comp_long_of_companions`: the pasting is
  invertible after some arrow, so split, with no hypothesis on the composite.
* `HigherCat.PointedMorita.SquareCalculus.isIso_long_of_companions`: the pasting is invertible.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

namespace SquareData

variable {C : SquareData.{u}} {m n : ℕ}

/-- An arrow with a section. -/
def IsSplitEpi (C : SquareData.{u}) {n : ℕ} (f : C.Mor n) : Prop :=
  ∃ (g : C.Mor n) (h : C.tgt g = C.src f), C.comp g f h = C.one (C.tgt f)

/-- An arrow is split when some arrow before it makes it invertible. -/
theorem IsIso.isSplitEpi_right {f g : C.Mor n} {h : C.tgt g = C.src f}
    (hgf : C.IsIso (C.comp g f h)) : C.IsSplitEpi f := by
  obtain ⟨k, h₁, h₂, -, e⟩ := hgf
  have hk : C.tgt k = C.src g := h₂.trans (C.src_comp g f h)
  refine ⟨C.comp k g hk, (C.tgt_comp k g hk).trans h, ?_⟩
  rw [C.assoc k g f hk h, e, C.tgt_comp]

/-- A split arrow after an invertible one is split. -/
theorem IsSplitEpi.comp_of_isIso {f g : C.Mor n} (hg : C.IsSplitEpi g) (hf : C.IsIso f)
    (h : C.tgt f = C.src g) : C.IsSplitEpi (C.comp f g h) := by
  obtain ⟨s, hs, e⟩ := hg
  obtain ⟨f', h₁, h₂, -, e'⟩ := hf
  have k₁ : C.tgt s = C.src f' := hs.trans (h.symm.trans h₁)
  have k₂ : C.tgt (C.comp s f' k₁) = C.src (C.comp f g h) := by
    rw [C.tgt_comp, h₂, C.src_comp]
  refine ⟨_, k₂, ?_⟩
  rw [C.assoc s f' _ k₁ (h₂.trans (C.src_comp f g h).symm), C.tgt_comp]
  refine (C.comp_congr rfl ?_ _).trans e
  rw [← C.assoc f' f g h₂ h]
  exact (C.comp_congr e' rfl _).trans (C.one_comp' _)

/-- The restriction of a composite, in terms of the restrictions of its factors. -/
theorem resM_comp_eq (θ : ⦋m⦌ ⟶ ⦋n⦌) {f g : C.Mor n} (h : C.tgt f = C.src g) {f' g' : C.Mor m}
    (hf : C.resM θ f = f') (hg : C.resM θ g = g') :
    ∃ h' : C.tgt f' = C.src g', C.resM θ (C.comp f g h) = C.comp f' g' h' := by
  subst hf hg
  exact ⟨_, C.resM_comp θ f g h⟩

/-- The restriction of a composite is an identity if those of the factors are. -/
theorem resM_comp_eq_one (θ : ⦋m⦌ ⟶ ⦋n⦌) {f g : C.Mor n} (h : C.tgt f = C.src g) {x : C.Ob m}
    (hf : C.resM θ f = C.one x) (hg : C.resM θ g = C.one x) :
    C.resM θ (C.comp f g h) = C.one x := by
  obtain ⟨h', e⟩ := resM_comp_eq θ h hf hg
  rw [e]
  exact C.comp_one' _

/-- An invertible arrow has an inverse with identity restrictions where the arrow has one. -/
theorem IsIso.exists_inv {f : C.Mor n} (hf : C.IsIso f) :
    ∃ (g : C.Mor n) (h : C.tgt f = C.src g), C.tgt g = C.src f ∧ C.IsIso g ∧
      C.comp f g h = C.one (C.src f) ∧ ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {x : C.Ob m},
        C.resM θ f = C.one x → C.resM θ g = C.one x := by
  obtain ⟨g, h, h', e, e'⟩ := hf
  refine ⟨g, h, h', ⟨f, h', h, by rw [e', h], by rw [e, h']⟩, e, fun θ x hx => ?_⟩
  have k : C.resM θ (C.comp g f h') = C.one x := by
    rw [e', C.resM_one, ← C.tgt_resM, hx, C.tgt_one]
  obtain ⟨k', e''⟩ := resM_comp_eq θ h' (rfl : C.resM θ g = C.resM θ g) hx
  exact (C.comp_one' k').symm.trans (e''.symm.trans k)

end SquareData

/-- The two edges of a triangle cover it. -/
theorem isCover_two :
    IsCover (n := 2) (vtx (m := 1) ![0, 1]) (vtx (m := 1) ![1, 2]) (vtx (m := 0) ![1])
      (vtx (m := 0) ![0]) := by
  have h := IsCover.interval 1 0 1
  convert h using 1 <;> decide

namespace SquareCalculus

open SquareData

variable (C : SquareCalculus.{u})

/-- The degenerate edge, written with its vertices. -/
theorem res_vtx_eq_deg (x : C.Ob 0) : C.res (vtx (n := 0) ![0, 0]) x = C.deg 1 x :=
  congrArg (C.res · x) (Subsingleton.elim _ _)

/-- Some composite of the edges `h₁` and `h₂` is isomorphic to the identity of `x` by an
isomorphism with identity sides. -/
def HasUnitComposite (x : C.Ob 0) (h₁ h₂ : C.Ob 1) : Prop :=
  ∃ (K : C.Ob 2) (κ : C.Mor 1), C.res (vtx ![0, 1]) K = h₁ ∧ C.res (vtx ![1, 2]) K = h₂ ∧
    C.src κ = C.res (vtx ![0, 2]) K ∧ C.tgt κ = C.deg 1 x ∧ C.IsIso κ ∧
    C.resM (vtx ![0]) κ = C.one x ∧ C.resM (vtx ![1]) κ = C.one x

/-- If some composite is the identity up to a globular isomorphism, then every composite is. -/
theorem HasUnitComposite.exists_iso {C : SquareCalculus.{u}} {x : C.Ob 0} {h₁ h₂ : C.Ob 1}
    (h : C.HasUnitComposite x h₁ h₂) {K : C.Ob 2} (e₁ : C.res (vtx ![0, 1]) K = h₁)
    (e₂ : C.res (vtx ![1, 2]) K = h₂) :
    ∃ κ : C.Mor 1, C.src κ = C.res (vtx ![0, 2]) K ∧ C.tgt κ = C.deg 1 x ∧ C.IsIso κ ∧
      C.resM (vtx ![0]) κ = C.one x ∧ C.resM (vtx ![1]) κ = C.one x := by
  obtain ⟨K₀, κ, d₁, d₂, hs, ht, hκ, hκ₀, hκ₁⟩ := h
  obtain ⟨w, ws, wt, w₁, w₂⟩ := C.exists_lift isCover_two K K₀ (C.one h₁) (C.one h₂)
    (by rw [C.src_one, e₁]) (by rw [C.tgt_one, d₁]) (by rw [C.src_one, e₂])
    (by rw [C.tgt_one, d₂]) (by rw [C.resM_one, C.resM_one, ← e₁, ← e₂, C.res_res, C.res_res,
      vtx_comp_vtx, vtx_comp_vtx]; congr 2; decide)
  have hw : C.IsIso w := C.isIso_of_cover isCover_two w (w₁ ▸ C.isIso_one _) (w₂ ▸ C.isIso_one _)
  have k : C.tgt (C.resM (vtx ![0, 2]) w) = C.src κ := by rw [C.tgt_resM, wt, hs]
  refine ⟨C.comp _ κ k, ?_, ?_, (hw.resM _).comp hκ k, ?_, ?_⟩
  · rw [C.src_comp, C.src_resM, ws]
  · rw [C.tgt_comp, ht]
  · refine C.resM_comp_eq_one _ k ?_ hκ₀
    have e : C.res (vtx ![0]) h₁ = x := by
      have h₀ := congrArg C.src hκ₀
      rw [C.src_resM, hs, C.res_res, C.src_one] at h₀
      rw [← d₁, C.res_res]
      refine Eq.trans ?_ h₀
      exact congrArg (C.res · K₀) (by decide)
    rw [C.resM_resM, ← e, ← C.resM_one, ← w₁, C.resM_resM]
    exact congrArg (C.resM · w) (by decide)
  · refine C.resM_comp_eq_one _ k ?_ hκ₁
    have e : C.res (vtx ![1]) h₂ = x := by
      have := congrArg C.src hκ₁
      rw [C.src_resM, hs, C.res_res, C.src_one] at this
      rw [← d₂, C.res_res]
      refine Eq.trans ?_ this
      exact congrArg (C.res · K₀) (by decide)
    rw [C.resM_resM, ← e, ← C.resM_one, ← w₂, C.resM_resM]
    exact congrArg (C.resM · w) (by decide)

/-- The pasting of the companion squares of `f`, of the degenerate square on `g` and of the
companion square of `g` becomes invertible after a suitable arrow with identity sides out of the
identity of `x`, when `f` followed by `g` is an identity. -/
theorem exists_isIso_comp_long_of_companions {x y : C.Ob 0} {f g : C.Mor 0}
    (hfg : C.tgt f = C.src g) (efg : C.comp f g hfg = C.one x) {h₁ h₂ : C.Ob 1}
    {p p' q q' : C.Mor 1} (ps : C.src p = h₁)
    (ps' : C.src p' = C.deg 1 x) (pt' : C.tgt p' = h₁)
    (p₀' : C.resM (vtx ![0]) p' = C.one x) (p₁' : C.resM (vtx ![1]) p' = f)
    (qs : C.src q = h₂) (qs' : C.src q' = C.deg 1 y) (qt' : C.tgt q' = h₂)
    (q₀' : C.resM (vtx ![0]) q' = C.one y) (q₁' : C.resM (vtx ![1]) q' = g)
    (fs : C.src f = x) (ft : C.tgt f = y)
    (hp : ∀ h k, C.IsIso (C.comp (C.comp p' p h) (C.degM 1 g) k))
    (hq : ∀ h k, C.IsIso (C.comp (C.degM 1 f) (C.comp q' q h) k))
    (Z : C.Mor 2) (hpg : C.tgt p = C.src (C.degM 1 g))
    (Z₁ : C.resM (vtx ![0, 1]) Z = C.comp p (C.degM 1 g) hpg)
    (Z₂ : C.resM (vtx ![1, 2]) Z = q) :
    ∃ (l : C.Mor 1) (h : C.tgt l = C.src (C.resM (vtx ![0, 2]) Z)), C.src l = C.deg 1 x ∧
      C.resM (vtx ![0]) l = C.one x ∧ C.resM (vtx ![1]) l = C.one x ∧
      C.IsIso (C.comp l (C.resM (vtx ![0, 2]) Z) h) := by
  have hfq : C.tgt (C.degM 1 f) = C.src q' := by rw [C.tgt_degM, ft, qs']
  have K₁ : C.res (vtx ![0, 1]) (C.src Z) = h₁ := by
    rw [← C.src_resM, Z₁, C.src_comp, ps]
  have K₂ : C.res (vtx ![1, 2]) (C.src Z) = h₂ := by rw [← C.src_resM, Z₂, qs]
  obtain ⟨Z', Zs', Zt', Z₁', Z₂'⟩ := C.exists_lift isCover_two (C.deg 2 x) (C.src Z) p'
    (C.comp (C.degM 1 f) q' hfq) (by rw [C.res_deg, ps']) (by rw [pt', K₁])
    (by rw [C.src_comp, C.src_degM, fs, C.res_deg]) (by rw [C.tgt_comp, qt', K₂]) (by
      obtain ⟨h', e⟩ := resM_comp_eq (vtx (n := 1) ![0]) hfq
        ((C.resM_degM _ f).trans (C.degM_zero f)) q₀'
      rw [p₁', e]
      exact (C.comp_one' h').symm)
  have hlong : C.IsIso (C.comp Z' Z Zt') := by
    refine C.isIso_of_cover isCover_two _ ?_ ?_
    · obtain ⟨h', e⟩ := resM_comp_eq (vtx ![0, 1]) Zt' Z₁' Z₁
      rw [e, ← C.assoc p' p _ (by rw [pt', ps]) hpg]
      exact hp _ _
    · obtain ⟨h', e⟩ := resM_comp_eq (vtx ![1, 2]) Zt' Z₂' Z₂
      rw [e, C.assoc _ q' q hfq (by rw [qt', qs])]
      exact hq _ _
  refine ⟨C.resM (vtx ![0, 2]) Z', by rw [C.tgt_resM, C.src_resM, Zt'], ?_, ?_, ?_,
    C.resM_comp (vtx ![0, 2]) Z' Z Zt' ▸ hlong.resM _⟩
  · rw [C.src_resM, Zs', C.res_deg]
  · rw [C.resM_resM, ← p₀', ← Z₁', C.resM_resM]
    exact congrArg (C.resM · Z') (by decide)
  · obtain ⟨h', e⟩ := resM_comp_eq (vtx (n := 1) ![1]) hfq
      ((C.resM_degM _ f).trans (C.degM_zero f)) q₁'
    rw [C.resM_resM, ← efg, ← e, ← Z₂', C.resM_resM]
    exact congrArg (C.resM · Z') (by decide)

/-- The pasting of the companion squares of `f`, of the degenerate square on `g` and of the
companion square of `g` is invertible, when `f` followed by `g` is an identity and a composite of
the companions is the identity up to a globular isomorphism. -/
theorem isIso_long_of_companions {x y : C.Ob 0} {f g : C.Mor 0} (hfg : C.tgt f = C.src g)
    (efg : C.comp f g hfg = C.one x) {h₁ h₂ : C.Ob 1} {p p' q q' : C.Mor 1}
    (ps : C.src p = h₁) (p₀ : C.resM (vtx ![0]) p = f)
    (ps' : C.src p' = C.deg 1 x) (pt' : C.tgt p' = h₁)
    (p₀' : C.resM (vtx ![0]) p' = C.one x) (p₁' : C.resM (vtx ![1]) p' = f)
    (qs : C.src q = h₂)
    (qs' : C.src q' = C.deg 1 y) (qt' : C.tgt q' = h₂)
    (q₀' : C.resM (vtx ![0]) q' = C.one y) (q₁' : C.resM (vtx ![1]) q' = g)
    (fs : C.src f = x) (ft : C.tgt f = y)
    (hp : ∀ h k, C.IsIso (C.comp (C.comp p' p h) (C.degM 1 g) k))
    (hq : ∀ h k, C.IsIso (C.comp (C.degM 1 f) (C.comp q' q h) k))
    (hK : C.HasUnitComposite x h₁ h₂) (Z : C.Mor 2) (Zt : C.tgt Z = C.deg 2 x)
    (hpg : C.tgt p = C.src (C.degM 1 g)) (Z₁ : C.resM (vtx ![0, 1]) Z = C.comp p (C.degM 1 g) hpg)
    (Z₂ : C.resM (vtx ![1, 2]) Z = q) : C.IsIso (C.resM (vtx ![0, 2]) Z) := by
  obtain ⟨l, hl, ls, l₀, l₁, hlong⟩ := C.exists_isIso_comp_long_of_companions hfg efg ps ps' pt'
    p₀' p₁' qs qs' qt' q₀' q₁' fs ft hp hq Z hpg Z₁ Z₂
  obtain ⟨κ, κs, κt, κiso, κ₀, κ₁⟩ := hK.exists_iso (K := C.src Z)
    (by rw [← C.src_resM, Z₁, C.src_comp, ps]) (by rw [← C.src_resM, Z₂, qs])
  obtain ⟨κ', κκ, κt', κiso', κe, κinv⟩ := κiso.exists_inv
  have ha : C.tgt l = C.src κ := by rw [hl, C.src_resM, κs]
  have hb : C.tgt κ' = C.src (C.resM (vtx ![0, 2]) Z) := by rw [κt', κs, C.src_resM]
  have hab : C.tgt (C.comp l κ ha) = C.src (C.comp κ' _ hb) := by
    rw [C.tgt_comp, C.src_comp, κκ]
  have key : C.IsIso (C.comp l κ ha) := by
    refine C.isIso_of_globular x _ _ hab ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [C.src_comp, ls, C.res_vtx_eq_deg]
    · rw [C.tgt_comp, κt, C.res_vtx_eq_deg]
    · rw [C.tgt_comp, C.tgt_resM, Zt, C.res_deg, C.res_vtx_eq_deg]
    · exact C.resM_comp_eq_one _ ha l₀ κ₀
    · refine C.resM_comp_eq_one _ hb (κinv _ κ₀) ?_
      obtain ⟨h', e⟩ := resM_comp_eq (vtx (n := 1) ![0]) hpg p₀
        ((C.resM_degM _ g).trans (C.degM_zero g))
      rw [C.resM_resM, ← efg, ← e, ← Z₁, C.resM_resM]
      exact congrArg (C.resM · Z) (by decide)
    · rw [C.resM_comp_eq_one _ ha l₁ κ₁]
      exact C.isIso_one _
    · have e : C.comp (C.comp l κ ha) (C.comp κ' _ hb) hab =
          C.comp l (C.resM (vtx ![0, 2]) Z) hl := by
        rw [C.assoc _ κ _ ha (κκ.trans (C.src_comp κ' _ hb).symm)]
        refine C.comp_congr rfl ?_ _
        rw [← C.assoc κ κ' _ κκ hb]
        exact (C.comp_congr κe rfl _).trans (C.one_comp' _)
      rw [e]
      exact hlong
  exact SquareData.IsIso.of_comp_left (IsIso.of_comp_right κiso key) hlong

end SquareCalculus

end HigherCat.PointedMorita
