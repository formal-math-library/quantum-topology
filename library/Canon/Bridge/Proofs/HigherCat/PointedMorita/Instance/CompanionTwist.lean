import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Companion

/-!
# A square with an invertible side

In a calculus of squares let `f : x → y` and `g : y → x` have invertible composite and have
companions `h₁`, `h₂` of which a composite is the identity of `x` up to a globular isomorphism.
Then `f` followed by `g` is a side of an invertible square between identities of `x` whose other
side is an identity: the long edge of the pasting of the two companion squares.

## Main results

* `HigherCat.PointedMorita.SquareCalculus.exists_isIso_side`.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.SquareCalculus

open SquareData

variable (C : SquareCalculus.{u})

/-- An invertible square with sides the identity and `f` followed by `g`. -/
theorem exists_isIso_side {x y : C.Ob 0} {f g : C.Mor 0} (fs : C.src f = x) (ft : C.tgt f = y)
    (gt : C.tgt g = x) (hfg : C.tgt f = C.src g) (hiso : C.IsIso (C.comp f g hfg))
    {h₁ h₂ : C.Ob 1} {p p' q q' : C.Mor 1}
    (ps : C.src p = h₁) (pt : C.tgt p = C.deg 1 y) (p₀ : C.resM (vtx ![0]) p = f)
    (p₁ : C.resM (vtx ![1]) p = C.one y)
    (ps' : C.src p' = C.deg 1 x) (pt' : C.tgt p' = h₁)
    (p₀' : C.resM (vtx ![0]) p' = C.one x) (p₁' : C.resM (vtx ![1]) p' = f)
    (qs : C.src q = h₂) (qt : C.tgt q = C.deg 1 x) (q₀ : C.resM (vtx ![0]) q = g)
    (qs' : C.src q' = C.deg 1 y) (qt' : C.tgt q' = h₂)
    (q₀' : C.resM (vtx ![0]) q' = C.one y) (q₁' : C.resM (vtx ![1]) q' = g)
    (hp : ∀ h k, C.IsIso (C.comp (C.comp p' p h) (C.degM 1 g) k))
    (hq : ∀ h k, C.IsIso (C.comp (C.degM 1 f) (C.comp q' q h) k))
    (hK : C.HasUnitComposite x h₁ h₂) :
    ∃ a : C.Mor 1, C.src a = C.deg 1 x ∧ C.tgt a = C.deg 1 x ∧ C.IsIso a ∧
      C.resM (vtx ![0]) a = C.one x ∧ C.resM (vtx ![1]) a = C.comp f g hfg := by
  have gs : C.src g = y := hfg.symm.trans ft
  have hpg : C.tgt p = C.src (C.degM 1 g) := by rw [pt, C.src_degM, gs]
  have hfq : C.tgt (C.degM 1 f) = C.src q' := by rw [C.tgt_degM, ft, qs']
  obtain ⟨K, κ, K₁, K₂, κs, κt, κiso, κ₀, κ₁⟩ := hK
  obtain ⟨Z, Zs, Zt, Z₁, Z₂⟩ := C.exists_lift isCover_two K (C.deg 2 x) (C.comp p (C.degM 1 g) hpg)
    q (by rw [C.src_comp, ps, K₁]) (by rw [C.tgt_comp, C.tgt_degM, gt, C.res_deg])
    (by rw [qs, K₂]) (by rw [qt, C.res_deg]) (by
      obtain ⟨h', e⟩ := resM_comp_eq (vtx (n := 1) ![1]) hpg p₁
        ((C.resM_degM _ g).trans (C.degM_zero g))
      rw [e, q₀]
      exact C.one_comp' h')
  obtain ⟨Z', Zs', Zt', Z₁', Z₂'⟩ := C.exists_lift isCover_two (C.deg 2 x) K p'
    (C.comp (C.degM 1 f) q' hfq) (by rw [C.res_deg, ps']) (by rw [pt', K₁])
    (by rw [C.src_comp, C.src_degM, fs, C.res_deg]) (by rw [C.tgt_comp, qt', K₂]) (by
      obtain ⟨h', e⟩ := resM_comp_eq (vtx (n := 1) ![0]) hfq
        ((C.resM_degM _ f).trans (C.degM_zero f)) q₀'
      rw [p₁', e]
      exact (C.comp_one' h').symm)
  have hZ : C.tgt Z' = C.src Z := Zt'.trans Zs.symm
  have hlong : C.IsIso (C.comp Z' Z hZ) := by
    refine C.isIso_of_cover isCover_two _ ?_ ?_
    · obtain ⟨h', e⟩ := resM_comp_eq (vtx ![0, 1]) hZ Z₁' Z₁
      rw [e, ← C.assoc p' p _ (by rw [pt', ps]) hpg]
      exact hp _ _
    · obtain ⟨h', e⟩ := resM_comp_eq (vtx ![1, 2]) hZ Z₂' Z₂
      rw [e, C.assoc _ q' q hfq (by rw [qt', qs])]
      exact hq _ _
  obtain ⟨κ', κκ, κt', κiso', κe, κinv⟩ := κiso.exists_inv
  obtain ⟨ε', εε, εt, εiso, εe, -⟩ := hiso.exists_inv
  rw [C.src_comp, fs] at εe
  have εs : C.src ε' = x := by rw [← εε, C.tgt_comp, gt]
  replace εt : C.tgt ε' = x := by rw [εt, C.src_comp, fs]
  have ha : C.tgt (C.resM (vtx ![0, 2]) Z') = C.src κ := by rw [C.tgt_resM, Zt', κs]
  have hb : C.tgt κ' = C.src (C.resM (vtx ![0, 2]) Z) := by rw [κt', κs, C.src_resM, Zs]
  have hb' : C.tgt (C.comp κ' _ hb) = C.src (C.degM 1 ε') := by
    rw [C.tgt_comp, C.tgt_resM, Zt, C.res_deg, C.src_degM, εs]
  have hab : C.tgt (C.comp _ κ ha) = C.src (C.comp (C.comp κ' _ hb) _ hb') := by
    rw [C.tgt_comp, C.src_comp, C.src_comp, κκ]
  have a₀ : C.resM (vtx ![0]) (C.comp _ κ ha) = C.one x := by
    refine C.resM_comp_eq_one _ ha ?_ κ₀
    rw [C.resM_resM, ← p₀', ← Z₁', C.resM_resM]
    exact congrArg (C.resM · Z') (by decide)
  have a₁ : C.resM (vtx ![1]) (C.comp _ κ ha) = C.comp f g hfg := by
    have e : C.resM (vtx ![1]) (C.resM (vtx ![0, 2]) Z') = C.comp f g hfg := by
      obtain ⟨h', e⟩ := resM_comp_eq (vtx (n := 1) ![1]) hfq
        ((C.resM_degM _ f).trans (C.degM_zero f)) q₁'
      rw [C.resM_resM, ← e, ← Z₂', C.resM_resM]
      exact congrArg (C.resM · Z') (by decide)
    obtain ⟨h', e'⟩ := resM_comp_eq _ ha e κ₁
    rw [e']
    exact C.comp_one' h'
  refine ⟨_, by rw [C.src_comp, C.src_resM, Zs', C.res_deg], by rw [C.tgt_comp, κt],
    ?_, a₀, a₁⟩
  refine C.isIso_of_globular x _ _ hab ?_ ?_ ?_ a₀ ?_ ?_ ?_
  · rw [C.src_comp, C.src_resM, Zs', C.res_deg, C.res_vtx_eq_deg]
  · rw [C.tgt_comp, κt, C.res_vtx_eq_deg]
  · rw [C.tgt_comp, C.tgt_degM, εt, C.res_vtx_eq_deg]
  · have e : C.resM (vtx ![0]) (C.comp κ' _ hb) = C.comp f g hfg := by
      have e' : C.resM (vtx ![0]) (C.resM (vtx ![0, 2]) Z) = C.comp f g hfg := by
        obtain ⟨h', e⟩ := resM_comp_eq (vtx (n := 1) ![0]) hpg p₀
          ((C.resM_degM _ g).trans (C.degM_zero g))
        rw [C.resM_resM, ← e, ← Z₁, C.resM_resM]
        exact congrArg (C.resM · Z) (by decide)
      obtain ⟨h', e''⟩ := resM_comp_eq _ hb (κinv _ κ₀) e'
      rw [e'']
      exact C.one_comp' h'
    obtain ⟨h', e'⟩ := resM_comp_eq _ hb' e ((C.resM_degM _ ε').trans (C.degM_zero ε'))
    rw [e']
    exact εe
  · exact a₁ ▸ hiso
  · have e : C.comp (C.comp _ κ ha) (C.comp (C.comp κ' _ hb) _ hb') hab =
        C.comp (C.resM (vtx ![0, 2]) (C.comp Z' Z hZ)) (C.degM 1 ε')
          (by rw [C.tgt_resM, C.tgt_comp, Zt, C.res_deg, C.src_degM, εs]) := by
      rw [← C.assoc _ _ _ (by rw [C.tgt_comp, C.src_comp, κκ]) hb']
      refine C.comp_congr ?_ rfl _
      rw [C.resM_comp, C.assoc _ κ _ ha (κκ.trans (C.src_comp κ' _ hb).symm)]
      refine C.comp_congr rfl ?_ _
      rw [← C.assoc κ κ' _ κκ hb]
      exact (C.comp_congr κe rfl _).trans (C.one_comp' _)
    rw [e]
    exact (hlong.resM _).comp (εiso.resM _) _

end HigherCat.PointedMorita.SquareCalculus
