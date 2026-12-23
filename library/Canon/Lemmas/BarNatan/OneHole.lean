/-
Planar algebras by placing one diagram into one hole.
-/
import Canon.BarNatan.PlanarAlgebra
import Canon.Lemmas.BarNatan.OneHole.Filled
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.BarNatan.RegionSubstRadial
import Canon.Lemmas.BarNatan.RegionSubstReindex

/-!
# Planar algebras by placing one diagram into one hole

The operations of a planar algebra are compatible with placing one diagram into one hole of a
diagram.  The structures `BarNatan.PlanarAlgebraB` and `BarNatan.OrientedPlanarAlgebra` ask for
compatibility with placing diagrams into all the holes at once; this file proves that the two laws
are the same.

## Main results

* `BarNatan.PlanarAlgebraB.exists_iff_oneHole`: planar algebras by placing one diagram into one
  hole.
* `BarNatan.OrientedPlanarAlgebra.exists_iff_oneHole`: the same for oriented planar algebras.
-/

namespace BarNatan

universe u

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

/-- Renaming the holes twice gives a record of the same diagram as renaming them once. -/
theorem reindex_reindex_iso {ι' ι'' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ι'']
    [DecidableEq ι''] (a : ι ≃ ι') (b : ι' ≃ ι'') (P : PlanarArcCode ι ks k) :
    Iso ((P.reindex a).reindex b) (P.reindex (a.trans b)) := by
  have h1 : ∀ y : ArcEnd ι ks k,
      ArcDiagram.reindexEnd b (ArcDiagram.reindexEnd a y) =
        ArcDiagram.reindexEnd (ks := ks) (a.trans b) y := by
    rintro (q | ⟨i, p⟩) <;> rfl
  have h2 : ∀ x : ArcEnd ι'' (fun j => ks (a.symm (b.symm j))) k,
      ArcDiagram.reindexEndSymm a (ArcDiagram.reindexEndSymm b x) =
        ArcDiagram.reindexEndSymm (ks := ks) (a.trans b) x := by
    rintro (q | ⟨c, p⟩) <;> rfl
  refine ⟨Equiv.refl _, Equiv.refl _, fun x => ?_, fun x => ?_, fun c => ?_,
    fun l => (congrFun Sym2.map_id' _).symm⟩
  · exact ((h1 _).trans (congrArg (fun w => ArcDiagram.reindexEnd (a.trans b)
      (P.toArcDiagram.pair w)) (h2 x))).symm
  · exact (congrArg P.region (h2 x)).symm
  · rcases c with _ | c <;> rfl

variable {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
  {ms : ∀ i j, μ i j → ℕ}
  {ιF : Type} [Fintype ιF] [DecidableEq ιF] {ιH : ι → Type} [∀ i, Fintype (ιH i)]
  [∀ i, DecidableEq (ιH i)] {ιK : Type} [Fintype ιK] [DecidableEq ιK]
  {ιW : Type} [Fintype ιW] [DecidableEq ιW]

/-- **Placing records into holes in two stages, with the holes renamed.**  Let `F` be a result of
placing the records `E i` into the holes of `D`, its holes renamed along `τF`; let the `H i` be
results of placing the records `G i j` into the holes of the `E i`, their holes renamed along
`τH i`; let `K` be a result of placing the `H i` into the holes of `D`, its holes renamed along
`τK`; and let `W` be a result of placing the `G i j` into the holes of `F`, its holes renamed along
`τW`.  Then `K` and `W` are, up to the numbering of the closed arcs and of the regions, one record
`L` whose holes are those of the `G i j`, with these holes renamed in two ways. -/
theorem IsSubst.exists_iso_reindex_of_assoc {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
    {G : ∀ i j, PlanarArcCode (μ i j) (ms i j) (ls i j)}
    {τF : (Σ i, κ i) ≃ ιF} {τH : ∀ i, (Σ j, μ i j) ≃ ιH i} {τK : (Σ i, ιH i) ≃ ιK}
    {τW : (Σ c : ιF, μ (τF.symm c).1 (τF.symm c).2) ≃ ιW}
    {F : PlanarArcCode ιF (fun c => ls (τF.symm c).1 (τF.symm c).2) k}
    {H : ∀ i, PlanarArcCode (ιH i)
      (fun c => ms i ((τH i).symm c).1 ((τH i).symm c).2) (ks i)}
    {K : PlanarArcCode ιK (fun c => ms (τK.symm c).1
      ((τH (τK.symm c).1).symm (τK.symm c).2).1 ((τH (τK.symm c).1).symm (τK.symm c).2).2) k}
    {W : PlanarArcCode ιW (fun c => ms (τF.symm (τW.symm c).1).1
      (τF.symm (τW.symm c).1).2 (τW.symm c).2) k}
    (hF : D.IsSubst E τF F) (hH : ∀ i, (E i).IsSubst (G i) (τH i) (H i))
    (hK : D.IsSubst H τK K)
    (hW : F.IsSubst (fun c => G (τF.symm c).1 (τF.symm c).2) τW W) :
    ∃ L : PlanarArcCode (Σ p : Σ i, κ i, μ p.1 p.2) (fun x => ms x.1.1 x.1.2 x.2) k,
      W.Iso (L.reindex ((Equiv.sigmaCongrLeft' τF).trans τW)) ∧
      K.Iso (L.reindex ((Equiv.sigmaAssoc fun i j => μ i j).trans
        ((Equiv.sigmaCongrRight τH).trans τK))) := by
  obtain ⟨F₀, hF₀⟩ := D.exists_isSubst E (Equiv.refl _)
  choose H₀ hH₀ using fun i => (E i).exists_isSubst (G i) (Equiv.refl _)
  obtain ⟨L, hL⟩ := F₀.exists_isSubst (fun p : Σ i, κ i => G p.1 p.2) (Equiv.refl _)
  obtain ⟨K₀, hK₀⟩ := D.exists_isSubst H₀ (Equiv.refl _)
  -- the two ways of placing the records in two stages, without renaming
  have hK₁ : D.IsSubst H₀ (Equiv.refl _) (L.reindex (Equiv.sigmaAssoc fun i j => μ i j)) :=
    IsSubst.of_iso_right ((IsSubst.assoc hF₀ hH₀ hK₀).iso (hL.reindex _)) hK₀
  refine ⟨L, ?_, ?_⟩
  · -- the holes of the first stage renamed
    have h1 : F.Iso (F₀.reindex τF) := hF.iso (hF₀.reindex τF)
    have h2 := (hL.reindex_left τF).reindex τW
    have h3 := IsSubst.of_iso h1 (fun c => Iso.refl _) hW
    exact (h3.iso h2).trans (reindex_reindex_iso _ _ _)
  · -- the holes of the second stage renamed
    have h1 : ∀ i, (H i).Iso ((H₀ i).reindex (τH i)) := fun i =>
      (hH i).iso ((hH₀ i).reindex (τH i))
    have h2 := (hK₁.reindex_right τH).reindex τK
    have h3 := IsSubst.of_iso (Iso.refl D) h1 hK
    exact ((h3.iso h2).trans (reindex_reindex_iso _ _ _)).trans (reindex_reindex_iso _ _ _)

end PlanarArcCode

namespace PlanarArcDiagram

section Assoc

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
  {ms : ∀ i j, μ i j → ℕ}
  {ιF : Type} [Fintype ιF] [DecidableEq ιF] {ιH : ι → Type} [∀ i, Fintype (ιH i)]
  [∀ i, DecidableEq (ιH i)] {ιK : Type} [Fintype ιK] [DecidableEq ιK]
  {ιW : Type} [Fintype ιW] [DecidableEq ιW]

/-- **Placing diagrams into holes in two stages.**  Whether the diagrams `G i j` are placed into
the holes of the `E i` first, or the `E i` into the holes of `D`, the result is one diagram, with
its holes renamed in two ways. -/
theorem IsSubst.exists_reindex_of_assoc {D : PlanarArcDiagram ι ks k}
    {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)}
    {G : ∀ i j, PlanarArcDiagram (μ i j) (ms i j) (ls i j)}
    {τF : (Σ i, κ i) ≃ ιF} {τH : ∀ i, (Σ j, μ i j) ≃ ιH i} {τK : (Σ i, ιH i) ≃ ιK}
    {τW : (Σ c : ιF, μ (τF.symm c).1 (τF.symm c).2) ≃ ιW}
    {F : PlanarArcDiagram ιF (fun c => ls (τF.symm c).1 (τF.symm c).2) k}
    {H : ∀ i, PlanarArcDiagram (ιH i)
      (fun c => ms i ((τH i).symm c).1 ((τH i).symm c).2) (ks i)}
    {K : PlanarArcDiagram ιK (fun c => ms (τK.symm c).1
      ((τH (τK.symm c).1).symm (τK.symm c).2).1 ((τH (τK.symm c).1).symm (τK.symm c).2).2) k}
    {W : PlanarArcDiagram ιW (fun c => ms (τF.symm (τW.symm c).1).1
      (τF.symm (τW.symm c).1).2 (τW.symm c).2) k}
    (hF : D.IsSubst E τF F) (hH : ∀ i, (E i).IsSubst (G i) (τH i) (H i))
    (hK : D.IsSubst H τK K)
    (hW : F.IsSubst (fun c => G (τF.symm c).1 (τF.symm c).2) τW W) :
    ∃ L : PlanarArcCode (Σ p : Σ i, κ i, μ p.1 p.2) (fun x => ms x.1.1 x.1.2 x.2) k,
      W = mk (L.reindex ((Equiv.sigmaCongrLeft' τF).trans τW)) ∧
      K = mk (L.reindex ((Equiv.sigmaAssoc fun i j => μ i j).trans
        ((Equiv.sigmaCongrRight τH).trans τK))) := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  choose e he using fun i => (E i).exists_mk
  obtain rfl : (fun i => mk (e i)) = E := funext he
  choose g hg using fun i j => (G i j).exists_mk
  obtain rfl : (fun i j => mk (g i j)) = G := funext fun i => funext (hg i)
  choose h hh using fun i => (H i).exists_mk
  obtain rfl : (fun i => mk (h i)) = H := funext hh
  obtain ⟨F, rfl⟩ := F.exists_mk
  obtain ⟨K, rfl⟩ := K.exists_mk
  obtain ⟨W, rfl⟩ := W.exists_mk
  obtain ⟨L, hLW, hLK⟩ := PlanarArcCode.IsSubst.exists_iso_reindex_of_assoc
    (isSubst_mk_iff.1 hF) (fun i => isSubst_mk_iff.1 (hH i)) (isSubst_mk_iff.1 hK)
    (isSubst_mk_iff.1 hW)
  exact ⟨L, mk_eq_mk_iff.2 hLW, mk_eq_mk_iff.2 hLK⟩

end Assoc

/-- A planar arc diagram with numbered holes is *radial* if it has one hole and its arcs join the
marked points of the hole with those of the outer circle radially. -/
inductive IsRadial : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}, PlanarArcDiagram (Fin d) ks k → Prop
  | mk {k : ℕ} (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
      (h : D.toArcDiagram = ArcDiagram.radial k) : IsRadial D

end PlanarArcDiagram

/-- **Planar algebras by placing one diagram into one hole.**  Operations of planar arc diagrams
are the operations of a planar algebra, in which diagrams are placed into all the holes at once,
exactly when the radial diagrams act as identities and placing one diagram into one hole composes
the operations: if `F` is the result of placing `E i` into the hole `i` of `D`, radial diagrams
leaving the other holes as they are, then the operation of `F` is the operation of `D` applied to
the result of the operation of `E i` in the place `i` and to the other inputs. -/
theorem PlanarAlgebraB.exists_iff_oneHole {P : ℕ → Type u}
    (op : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
      PlanarArcDiagram (Fin d) ks k → (∀ i, P (ks i)) → P k) :
    (∃ A : PlanarAlgebraB P, ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
        (D : PlanarArcDiagram (Fin d) ks k) (x : ∀ i, P (ks i)), A.op D x = op D x) ↔
      (∀ (k : ℕ) (D : PlanarArcDiagram (Fin 1) (fun _ => k) k),
        D.toArcDiagram = ArcDiagram.radial k → ∀ x : P k, op D (fun _ => x) = x) ∧
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (i : Fin d)
        {e : Fin d → ℕ} {ls : ∀ j, Fin (e j) → ℕ}
        (E : ∀ j, PlanarArcDiagram (Fin (e j)) (ls j) (ks j))
        (F : PlanarArcDiagram (Fin (∑ j, e j))
          (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k),
        (∀ j ≠ i, (E j).IsRadial) → D.IsSubst E finSigmaFinEquiv F → ∀ x : ∀ j l, P (ls j l),
          op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
            op D fun j => op (E j) (x j) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun k D hD x => (hA D _).symm.trans (A.op_radial k D hD x),
      fun D i _ _ E F _ h x => ?_⟩
    rw [← hA, ← hA, A.op_subst D E F h x]
    exact congrArg (A.op D) (funext fun j => hA _ _)
  · rintro ⟨hR, hone⟩
    choose R hR' using fun k => (ArcDiagram.isDrawable_radial k).exists_planarArcDiagram
    refine ⟨⟨op, hR, fun {d ks k} D {e ls} E F h x => ?_⟩, fun _ _ => rfl⟩
    refine FilledDiagram.op_join (𝒟 := fun d ks k => PlanarArcDiagram (Fin d) ks k) op
      (fun D Φ F => D.IsSubst (fun i => (Φ i).2.2.1) finSigmaFinEquiv F)
      (fun D Φ => D.exists_isSubst (fun i => (Φ i).2.2.1) finSigmaFinEquiv) R
      (fun k z => hR k _ (hR' k) z) ?_ ?_ ?_ ?_ D (fun i => ⟨e i, ls i, E i, x i⟩) F h
    · -- radial diagrams in all the holes
      intro d ks k D x F hF
      have hD : D.IsSubst (fun i => R (ks i)) (Equiv.sigmaUnique (Fin d) fun _ => Fin 1) D := by
        obtain ⟨d, rfl⟩ := D.exists_mk
        choose r hr using fun k => (R k).exists_mk
        exact ⟨d, fun i => r (ks i), d, rfl, fun i => hr (ks i), rfl,
          PlanarArcCode.isSubst_radial_right d _ fun i => by rw [← hR' (ks i), ← hr]; rfl⟩
      exact (FilledDiagram.eq_of_numbering (𝒟 := fun d ks k => PlanarArcDiagram (Fin d) ks k)
        (fun p : Σ _ : Fin d, Fin 1 => x p.1) (Equiv.sigmaUnique (Fin d) fun _ => Fin 1)
        finSigmaFinEquiv (fun a b hab => finSigmaFinEquiv_lt_of_fst_lt _ _ _ _ hab)
        (fun τ F => D.IsSubst (fun i => R (ks i)) τ F) (fun h h' => h.unique h') hD hF).symm
    · -- a diagram in the hole of a radial diagram
      rintro k ⟨n, l, D, x⟩ F hF
      have hD : (R k).IsSubst (fun _ => D) (Equiv.uniqueSigma fun _ : Fin 1 => Fin n) D := by
        obtain ⟨d, rfl⟩ := D.exists_mk
        obtain ⟨r, hr⟩ := (R k).exists_mk
        exact ⟨r, fun _ => d, d, hr, fun _ => rfl, rfl,
          PlanarArcCode.isSubst_radial_left r d (by rw [← hR' k, ← hr]; rfl)⟩
      exact (FilledDiagram.eq_of_numbering (𝒟 := fun d ks k => PlanarArcDiagram (Fin d) ks k)
        (fun p : Σ _ : Fin 1, Fin n => x p.2) (Equiv.uniqueSigma fun _ : Fin 1 => Fin n)
        finSigmaFinEquiv (fun a b hab => finSigmaFinEquiv_lt_of_snd_lt _ _ _ hab)
        (fun τ F => (R k).IsSubst (fun _ => D) τ F) (fun h h' => h.unique h') hD hF).symm
    · -- diagrams placed in two stages
      intro d ks k D Φ F Ψ H T W hF hH hT hW
      obtain ⟨L, hW, hT⟩ := hF.exists_reindex_of_assoc hH hT hW
      exact (FilledDiagram.eq_of_numbering (𝒟 := fun d ks k => PlanarArcDiagram (Fin d) ks k)
        (fun q : Σ p : Σ i, Fin (Φ i).1, Fin (Ψ p.1 p.2).1 => (Ψ q.1.1 q.1.2).2.2.2 q.2) _ _
        (strictMono_sigmaAssoc fun i j => (Ψ i j).1)
        (fun τ F => F = PlanarArcDiagram.mk (L.reindex τ)) (fun h h' => h.trans h'.symm)
        hW hT).symm
    · -- one diagram in one hole
      intro d ks k D i Φ F hF h
      refine hone D i (fun j => (Φ j).2.2.1) F (fun j hj => ?_) hF fun j => (Φ j).2.2.2
      obtain ⟨z, hz⟩ := h j hj
      rw [hz]
      exact .mk _ (hR' _)

namespace OrientedPlanarArcDiagram

/-- There are radial oriented diagrams. -/
theorem exists_radial (s : List Bool) : ∃ R : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s,
    R.toArcDiagram = ArcDiagram.radial s.length := by
  obtain ⟨r, hr⟩ := (ArcDiagram.isDrawable_radial s.length).exists_planarArcCode
  have hl : r.toArcDiagram.loops = 0 := congrArg ArcDiagram.loops hr
  refine ⟨mk (.mk r (fun l => absurd l.2 (by omega)) (fun l => absurd l.2 (by omega)) ?_), hr⟩
  rw [hr]
  rintro (q | ⟨i, p⟩)
  · rfl
  · exact (Bool.not_not _).symm

section Assoc

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
  {us : ∀ i j, μ i j → List Bool}
  {ιF : Type} [Fintype ιF] [DecidableEq ιF] {ιH : ι → Type} [∀ i, Fintype (ιH i)]
  [∀ i, DecidableEq (ιH i)] {ιK : Type} [Fintype ιK] [DecidableEq ιK]
  {ιW : Type} [Fintype ιW] [DecidableEq ιW]

/-- **Placing oriented diagrams into holes in two stages.**  Whether the diagrams `G i j` are
placed into the holes of the `E i` first, or the `E i` into the holes of `D`, the result is one
diagram, with its holes renamed in two ways. -/
theorem IsSubst.exists_reindex_of_assoc {D : OrientedPlanarArcDiagram ι ss s}
    {E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)}
    {G : ∀ i j, OrientedPlanarArcDiagram (μ i j) (us i j) (ts i j)}
    {τF : (Σ i, κ i) ≃ ιF} {τH : ∀ i, (Σ j, μ i j) ≃ ιH i} {τK : (Σ i, ιH i) ≃ ιK}
    {τW : (Σ c : ιF, μ (τF.symm c).1 (τF.symm c).2) ≃ ιW}
    {F : OrientedPlanarArcDiagram ιF (fun c => ts (τF.symm c).1 (τF.symm c).2) s}
    {H : ∀ i, OrientedPlanarArcDiagram (ιH i)
      (fun c => us i ((τH i).symm c).1 ((τH i).symm c).2) (ss i)}
    {K : OrientedPlanarArcDiagram ιK (fun c => us (τK.symm c).1
      ((τH (τK.symm c).1).symm (τK.symm c).2).1 ((τH (τK.symm c).1).symm (τK.symm c).2).2) s}
    {W : OrientedPlanarArcDiagram ιW (fun c => us (τF.symm (τW.symm c).1).1
      (τF.symm (τW.symm c).1).2 (τW.symm c).2) s}
    (hF : D.IsSubst E τF F) (hH : ∀ i, (E i).IsSubst (G i) (τH i) (H i))
    (hK : D.IsSubst H τK K)
    (hW : F.IsSubst (fun c => G (τF.symm c).1 (τF.symm c).2) τW W) :
    ∃ L : OrientedPlanarArcCode (Σ p : Σ i, κ i, μ p.1 p.2) (fun x => us x.1.1 x.1.2 x.2) s,
      W = mk (L.reindex ((Equiv.sigmaCongrLeft' τF).trans τW)) ∧
      K = mk (L.reindex ((Equiv.sigmaAssoc fun i j => μ i j).trans
        ((Equiv.sigmaCongrRight τH).trans τK))) := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  choose e he using fun i => (E i).exists_mk
  obtain rfl : (fun i => mk (e i)) = E := funext he
  choose g hg using fun i j => (G i j).exists_mk
  obtain rfl : (fun i j => mk (g i j)) = G := funext fun i => funext (hg i)
  choose h hh using fun i => (H i).exists_mk
  obtain rfl : (fun i => mk (h i)) = H := funext hh
  obtain ⟨F, rfl⟩ := F.exists_mk
  obtain ⟨K, rfl⟩ := K.exists_mk
  obtain ⟨W, rfl⟩ := W.exists_mk
  obtain ⟨L, hLW, hLK⟩ := OrientedPlanarArcCode.IsSubst.exists_iso_reindex_of_assoc
    (isSubst_mk_iff.1 hF) (fun i => isSubst_mk_iff.1 (hH i)) (isSubst_mk_iff.1 hK)
    (isSubst_mk_iff.1 hW)
  exact ⟨L, mk_eq_mk_iff.2 hLW, mk_eq_mk_iff.2 hLK⟩

end Assoc

/-- An oriented planar arc diagram with numbered holes is *radial* if it has one hole and its arcs
join the marked points of the hole with those of the outer circle radially. -/
inductive IsRadial :
    ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}, OrientedPlanarArcDiagram (Fin d) ss s → Prop
  | mk {s : List Bool} (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s)
      (h : D.toArcDiagram = ArcDiagram.radial s.length) : IsRadial D

end OrientedPlanarArcDiagram

/-- **Oriented planar algebras by placing one diagram into one hole.**  Operations of oriented
planar arc diagrams are the operations of an oriented planar algebra, in which diagrams are placed
into all the holes at once, exactly when the radial diagrams act as identities and placing one
diagram into one hole composes the operations: if `F` is the result of placing `E i` into the hole
`i` of `D`, radial diagrams leaving the other holes as they are, then the operation of `F` is the
operation of `D` applied to the result of the operation of `E i` in the place `i` and to the other
inputs. -/
theorem OrientedPlanarAlgebra.exists_iff_oneHole {P : List Bool → Type u}
    (op : ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool},
      OrientedPlanarArcDiagram (Fin d) ss s → (∀ i, P (ss i)) → P s) :
    (∃ A : OrientedPlanarAlgebra P, ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
        (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : ∀ i, P (ss i)), A.op D x = op D x) ↔
      (∀ (s : List Bool) (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s),
        D.toArcDiagram = ArcDiagram.radial s.length → ∀ x : P s, op D (fun _ => x) = x) ∧
      ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
        (D : OrientedPlanarArcDiagram (Fin d) ss s) (i : Fin d)
        {e : Fin d → ℕ} {ts : ∀ j, Fin (e j) → List Bool}
        (E : ∀ j, OrientedPlanarArcDiagram (Fin (e j)) (ts j) (ss j))
        (F : OrientedPlanarArcDiagram (Fin (∑ j, e j))
          (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s),
        (∀ j ≠ i, (E j).IsRadial) → D.IsSubst E finSigmaFinEquiv F → ∀ x : ∀ j l, P (ts j l),
          op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
            op D fun j => op (E j) (x j) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun k D hD x => (hA D _).symm.trans (A.op_radial k D hD x),
      fun D i _ _ E F _ h x => ?_⟩
    rw [← hA, ← hA, A.op_subst D E F h x]
    exact congrArg (A.op D) (funext fun j => hA _ _)
  · rintro ⟨hR, hone⟩
    choose R hR' using OrientedPlanarArcDiagram.exists_radial
    refine ⟨⟨op, hR, fun {d ks k} D {e ls} E F h x => ?_⟩, fun _ _ => rfl⟩
    refine FilledDiagram.op_join (𝒟 := fun d ss s => OrientedPlanarArcDiagram (Fin d) ss s) op
      (fun D Φ F => D.IsSubst (fun i => (Φ i).2.2.1) finSigmaFinEquiv F)
      (fun D Φ => D.exists_isSubst (fun i => (Φ i).2.2.1) finSigmaFinEquiv) R
      (fun k z => hR k _ (hR' k) z) ?_ ?_ ?_ ?_ D (fun i => ⟨e i, ls i, E i, x i⟩) F h
    · -- radial diagrams in all the holes
      intro d ss s D x F hF
      exact (FilledDiagram.eq_of_numbering
        (𝒟 := fun d ss s => OrientedPlanarArcDiagram (Fin d) ss s)
        (fun p : Σ _ : Fin d, Fin 1 => x p.1) (Equiv.sigmaUnique (Fin d) fun _ => Fin 1)
        finSigmaFinEquiv (fun a b hab => finSigmaFinEquiv_lt_of_fst_lt _ _ _ _ hab)
        (fun τ F => D.IsSubst (fun i => R (ss i)) τ F) (fun h h' => h.unique h')
        (D.isSubst_radial_right _ fun i => hR' (ss i)) hF).symm
    · -- a diagram in the hole of a radial diagram
      rintro s ⟨n, l, D, x⟩ F hF
      exact (FilledDiagram.eq_of_numbering
        (𝒟 := fun d ss s => OrientedPlanarArcDiagram (Fin d) ss s)
        (fun p : Σ _ : Fin 1, Fin n => x p.2) (Equiv.uniqueSigma fun _ : Fin 1 => Fin n)
        finSigmaFinEquiv (fun a b hab => finSigmaFinEquiv_lt_of_snd_lt _ _ _ hab)
        (fun τ F => (R s).IsSubst (fun _ => D) τ F) (fun h h' => h.unique h')
        ((R s).isSubst_radial (hR' s) D) hF).symm
    · -- diagrams placed in two stages
      intro d ks k D Φ F Ψ H T W hF hH hT hW
      obtain ⟨L, hW, hT⟩ := hF.exists_reindex_of_assoc hH hT hW
      exact (FilledDiagram.eq_of_numbering
        (𝒟 := fun d ss s => OrientedPlanarArcDiagram (Fin d) ss s)
        (fun q : Σ p : Σ i, Fin (Φ i).1, Fin (Ψ p.1 p.2).1 => (Ψ q.1.1 q.1.2).2.2.2 q.2) _ _
        (strictMono_sigmaAssoc fun i j => (Ψ i j).1)
        (fun τ F => F = OrientedPlanarArcDiagram.mk (L.reindex τ)) (fun h h' => h.trans h'.symm)
        hW hT).symm
    · -- one diagram in one hole
      intro d ks k D i Φ F hF h
      refine hone D i (fun j => (Φ j).2.2.1) F (fun j hj => ?_) hF fun j => (Φ j).2.2.2
      obtain ⟨z, hz⟩ := h j hj
      rw [hz]
      exact .mk _ (hR' _)

end BarNatan
