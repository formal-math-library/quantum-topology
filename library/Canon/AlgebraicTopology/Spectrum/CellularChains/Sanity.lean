import Canon.AlgebraicTopology.Spectrum.CellularChains

open CategoryTheory Limits OnePoint Topology unitInterval
open scoped DirectSum

universe u v w

noncomputable section

namespace CoordinateFree.Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {R : Type w} [CommRing R] {E : Spectrum.{u, v} A}

/-- The spectrum with every level a point. -/
def unitPre (A : IndexingSet U) : Prespectrum.{u, v} A where
  space _ := PUnit
  base _ := PUnit.unit
  structureMap _ _ _ := ContinuousMap.const _ PUnit.unit
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The zero spectrum `*`: every level a point. -/
def unitSpectrum (A : IndexingSet U) : Spectrum.{u, v} A :=
  ⟨unitPre A, fun V W h =>
    let e : PUnit ≃ₜ ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(W.1 ⊓ V.1ᗮ))
        ((unitPre.{u, v} A).base W) :=
      { toFun := (unitPre.{u, v} A).adjointStructureMap V W h
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_const }
    e.isHomeomorph⟩

theorem isZero_unitSpectrum (A : IndexingSet U) : IsZero (unitSpectrum.{u, v} A) where
  unique_to Y := ⟨⟨⟨ObjectProperty.homMk (Prespectrum.constHom _ Y.obj)⟩, fun f =>
    ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun _ =>
      show f.hom.map V PUnit.unit = Y.obj.base V from f.hom.map_base V))⟩⟩
  unique_from Y := ⟨⟨⟨ObjectProperty.homMk (Prespectrum.constHom Y.obj _)⟩, fun _ =>
    ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ =>
      ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _))⟩⟩

/-- Two maps `X → Y` that factor through zero spectra are equal. -/
theorem comp_eq_comp_of_isZero {X Y Z Z' : Spectrum.{u, v} A} (hZ : IsZero Z) (hZ' : IsZero Z')
    (a : X ⟶ Z) (b : Z ⟶ Y) (c : X ⟶ Z') (d : Z' ⟶ Y) : a ≫ b = c ≫ d := by
  rw [hZ.eq_of_src b (hZ.to_ Z' ≫ d), ← Category.assoc, hZ'.eq_of_tgt (a ≫ hZ.to_ Z') c]

/-- Degenerate case: a zero spectrum `Q` is the quotient of `𝟙 Q` by `𝟙 Q`. Fails if the quotient
is defined by a pullback (fibre) square or by a condition excluding the identity.
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem isQuotient_id_of_isZero {Q : Spectrum.{u, v} A} (hQ : IsZero Q) :
    IsQuotient (𝟙 Q) (𝟙 Q) :=
  ⟨Q, hQ, by
    rw [hQ.eq_of_src (hQ.from_ Q) (𝟙 Q), hQ.eq_of_src (hQ.to_ Q) (𝟙 Q)]
    exact IsPushout.of_id_fst⟩

/-- An isomorphism `φ` attaches no cells. -/
def attachCellsOfIsIso {X Y : Spectrum.{u, v} A} (φ : X ⟶ Y) [IsIso φ] :
    HomotopicalAlgebra.AttachCells.{v} (basicCell (A := A)) φ where
  ι := PEmpty
  π i := i.elim
  cofan₁ := Cofan.mk (unitSpectrum A) fun i => i.elim
  cofan₂ := Cofan.mk (unitSpectrum A) fun i => i.elim
  isColimit₁ := Cofan.IsColimit.mk _ (fun t => (isZero_unitSpectrum A).to_ t.pt)
    (fun _ j => j.elim) (fun _ _ _ => (isZero_unitSpectrum A).eq_of_src _ _)
  isColimit₂ := Cofan.IsColimit.mk _ (fun t => (isZero_unitSpectrum A).to_ t.pt)
    (fun _ j => j.elim) (fun _ _ _ => (isZero_unitSpectrum A).eq_of_src _ _)
  m := 𝟙 _
  hm i := i.elim
  g₁ := (isZero_unitSpectrum A).to_ X
  g₂ := (isZero_unitSpectrum A).to_ Y
  isPushout := IsPushout.of_vert_isIso ⟨(isZero_unitSpectrum A).eq_of_src _ _⟩

/-- The stages `X, Y, Y, …` of a relative cell complex with one round of cells. -/
def oneStepObj (X Y : Spectrum.{u, v} A) : ℕ → Spectrum.{u, v} A
  | 0 => X
  | _ + 1 => Y

/-- The maps of `oneStepObj`: `f : X → Y` out of stage `0`, identities otherwise. -/
def oneStepMap {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) :
    ∀ m n : ℕ, m ≤ n → (oneStepObj X Y m ⟶ oneStepObj X Y n)
  | 0, 0, _ => 𝟙 _
  | 0, _ + 1, _ => f
  | _ + 1, _ + 1, _ => 𝟙 _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)

/-- The sequence `X → Y → Y → ⋯`. -/
def oneStepFunctor {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) : ℕ ⥤ Spectrum.{u, v} A where
  obj := oneStepObj X Y
  map g := oneStepMap f _ _ (leOfHom g)
  map_id n := by cases n <;> rfl
  map_comp {m n l} g g' := by
    have hmn := leOfHom g
    have hnl := leOfHom g'
    cases m <;> cases n <;> cases l <;>
      first
      | exact absurd hmn (Nat.not_succ_le_zero _)
      | exact absurd hnl (Nat.not_succ_le_zero _)
      | exact (Category.comp_id _).symm

/-- The cocone of `X → Y → Y → ⋯` with vertex `Y`. -/
def oneStepIncl {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) :
    oneStepFunctor f ⟶ (Functor.const ℕ).obj Y where
  app
    | 0 => f
    | _ + 1 => 𝟙 Y
  naturality {m n} g := by
    have hmn := leOfHom g
    cases m <;> cases n <;>
      first
      | exact absurd hmn (Nat.not_succ_le_zero _)
      | rfl

/-- `Y` is the colimit of `X → Y → Y → ⋯`. -/
def oneStepIsColimit {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) :
    IsColimit (Cocone.mk Y (oneStepIncl f)) where
  desc s := s.ι.app 1
  fac s j := by
    cases j with
    | zero => exact s.w (homOfLE (Nat.zero_le 1))
    | succ j =>
      refine (Category.id_comp _).trans ?_
      rw [← s.w (homOfLE (Nat.le_add_left 1 j) : (1 : ℕ) ⟶ j + 1)]
      exact Category.id_comp _
  uniq s m hm := (Category.id_comp m).symm.trans (hm 1)

/-- The relative basic-cell complex with the one round of cells `a` (at step `0`). -/
def relativeCellComplexOfAttachCells {X Y : Spectrum.{u, v} A} {f : X ⟶ Y}
    (a : HomotopicalAlgebra.AttachCells.{v} (basicCell (A := A)) f) :
    HomotopicalAlgebra.RelativeCellComplex.{v} (fun _ : ℕ => basicCell (A := A)) f where
  F := oneStepFunctor f
  isoBot := Iso.refl X
  incl := oneStepIncl f
  isColimit := oneStepIsColimit f
  fac := Category.id_comp f
  attachCells
    | 0, _ => a
    | _ + 1, _ => attachCellsOfIsIso (𝟙 Y)

/-- Degenerate case: an isomorphism is a relative basic-cell complex (with no cells). Fails if a
cell attachment is required to attach at least one cell.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem isCellAttachment_of_isIso {X Y : Spectrum.{u, v} A} (φ : X ⟶ Y) [IsIso φ] :
    IsCellAttachment φ :=
  ⟨relativeCellComplexOfAttachCells (attachCellsOfIsIso φ)⟩

/-- Degenerate case: a homology theory vanishes on a zero spectrum (exactness of
`k_n(Q) → k_n(Q) → k_n(Q)` along the identities). Fails if the quotient is not a pushout or if
exactness at `k_n(E)` is dropped.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem HomologyTheory.subsingleton_of_isZero (k : HomologyTheory A R) (n : ℤ)
    {Q : Spectrum.{u, v} A} (hQ : IsZero Q) : Subsingleton ((k.obj n).obj Q) := by
  have h := k.exact_map_map n _ _ (isCellAttachment_of_isIso (𝟙 Q)) (isQuotient_id_of_isZero hQ)
  rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id] at h
  exact ⟨fun x y => ((h x).2 ⟨x, rfl⟩).trans ((h y).2 ⟨y, rfl⟩).symm⟩

/-- Unfolding (the second half of the axiom `bijective_toModule`, not a derived property):
every class of `k_n(∐ X_j)` is a sum of classes from the summands. Fails if additivity is weakened
to injectivity of `⨁ k_n(X_j) → k_n(∐ X_j)`.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem HomologyTheory.surjective_toModule (k : HomologyTheory A R) (n : ℤ) {J : Type v}
    [DecidableEq J] (X : J → Spectrum.{u, v} A) (c : Cofan X) (hc : IsColimit c) :
    Function.Surjective (DirectSum.toModule R J ((k.obj n).obj c.pt)
      fun j => ((k.obj n).map (c.inj j)).hom) :=
  (k.bijective_toModule n X c hc).2

/-- Characterisation (derived from exactness): for a relative basic-cell complex `i : F → E` out
of a zero spectrum `F` with quotient `p : E → E/F`, `k_n(p) : k_n(E) → k_n(E/F)` is bijective
(injective by exactness at `k_n(E)`, as `k_n(F) = 0`; surjective by exactness at `k_n(E/F)`, as `∂`
lands in `k_{n-1}(F) = 0`). Fails if exactness at `k_n(E)` or at `k_n(E/F)` is dropped.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem HomologyTheory.bijective_map_of_isZero (k : HomologyTheory A R) (n : ℤ)
    {F E Q : Spectrum.{u, v} A} (i : F ⟶ E) (p : E ⟶ Q) (hF : IsZero F)
    (hi : IsCellAttachment i) (hq : IsQuotient i p) :
    Function.Bijective ((k.obj n).map p).hom := by
  have := k.subsingleton_of_isZero n hF
  have := k.subsingleton_of_isZero (n - 1) hF
  refine ⟨?_, fun y => (k.exact_map_δ n (n - 1) (Int.sub_add_cancel n 1) i p hi hq y).1
    (Subsingleton.elim _ _)⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := (k.exact_map_map n i p hi hq x).1 hx
  rw [Subsingleton.elim z 0, map_zero]

namespace CWFiltration

variable (F : E.CWFiltration) (k : HomologyTheory A R)

/-- Non-instance: the constant filtration `E_n = E` of a nonzero spectrum is not a CW filtration
(a nonzero `E` has a cell, and a cell lies in `E_n` only from some `n` on). Fails if the condition
that each cell enters the filtration at a finite stage is dropped.
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem not_forall_isIso_incl (hE : ¬ IsZero E) : ¬ ∀ n, IsIso (F.incl.app n) := by
  intro h
  have hZ := F.isZero_zero
  obtain ⟨γ⟩ : Nonempty F.cells.Cells := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    refine hE (hZ.of_iso ⟨hZ.from_ E, hZ.to_ E, ?_, hZ.eq_of_src _ _⟩)
    exact F.cells.hom_ext (hZ.eq_of_src _ _) fun γ => hc.elim γ
  obtain ⟨n₀, hn₀⟩ := F.mem_stage γ
  have := h (n₀ - 1)
  have := (hn₀ (n₀ - 1)).1 ⟨γ.ι ≫ inv (F.incl.app (n₀ - 1)), by simp⟩
  omega

/-- Degenerate case: every stage `E_n` of a CW filtration of a zero spectrum is a zero spectrum
(`E_n → E` is a monomorphism into a zero object). Fails if the stages are not required to be
subobjects of `E`.
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem isZero_stage_of_isZero (hE : IsZero E) (n : ℤ) : IsZero (F.stage.obj n) := by
  have := F.mono_incl n
  have hid : 𝟙 _ = F.incl.app n ≫ hE.to_ (F.stage.obj n) :=
    (cancel_mono (F.incl.app n)).1 (hE.eq_of_tgt _ _)
  exact ⟨fun Y => ⟨⟨⟨F.incl.app n ≫ hE.to_ Y⟩, fun f => by
      rw [← Category.id_comp f, hid, Category.assoc, hE.eq_of_src (hE.to_ _ ≫ f) (hE.to_ Y)]
      rfl⟩⟩,
    fun Y => ⟨⟨⟨hE.from_ Y ≫ hE.to_ _⟩, fun f =>
      (cancel_mono (F.incl.app n)).1 (hE.eq_of_tgt _ _)⟩⟩⟩

/-- Degenerate case: if `E_n/E_{n-1}` is a zero spectrum (no cells at stage `n`),
`C_n(E; k) = 0`. Fails if `C_n` is `k_n(E_n)` rather than `k_n(E_n/E_{n-1})`, or if the quotient is
a fibre rather than a cofibre.
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem cellularChains_X_subsingleton (n : ℤ) (hQ : IsZero (F.quotient n)) :
    Subsingleton ((F.cellularChains k).X n) :=
  k.subsingleton_of_isZero n hQ

/-- Characterisation: `∂ : C_n(E; k) → C_{n-1}(E; k)` is the connecting map
`k_n(E_n/E_{n-1}) → k_{n-1}(E_{n-1})` followed by the projection to `k_{n-1}(E_{n-1}/E_{n-2})`,
with no sign. Fails under a zero or negated boundary.
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem cellularChains_d (n : ℤ) :
    (F.cellularChains k).d n (n - 1) = k.δ n (n - 1) (Int.sub_add_cancel n 1) _ _
      ⟨F.step n⟩ (F.isQuotient n) ≫ (k.obj (n - 1)).map (F.proj (n - 1)) := by
  have hs : F.stage.map (homOfLE (le_refl (n - 1))) = 𝟙 _ := F.stage.map_id _
  simp only [cellularChains, dif_pos (Int.sub_add_cancel n 1), hs, Category.id_comp]

/-- Functoriality: the identity map of filtrations induces the identity chain map. Fails under a
sign or a map built from the stages rather than the quotients.
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem cellularChains_map_id : cellularChains.map (Hom.id F) k = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun n =>
    ((k.obj n).map_id _).trans (HomologicalComplex.id_f (F.cellularChains k) n).symm

/-- Functoriality: a composite of maps of filtrations induces the composite chain map. Fails under
a sign or the opposite composition order.
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem cellularChains_map_comp {E' E'' : Spectrum.{u, v} A} {F' : CWFiltration E'}
    {F'' : CWFiltration E''} (φ : Hom F F') (ψ : Hom F' F'') :
    cellularChains.map (φ.comp ψ) k = cellularChains.map φ k ≫ cellularChains.map ψ k :=
  HomologicalComplex.hom_ext _ _ fun n =>
    ((k.obj n).map_comp _ _).trans
      (HomologicalComplex.comp_f (cellularChains.map φ k) (cellularChains.map ψ k) n).symm

/-- Characterisation: `j` sends `x ∈ k_n(E_s)` in summand `(s, n)` to its image in
`k_n(E_s/E_{s-1})`, same summand. Fails if `j` is induced by another map or shifts the summand.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem exactCouple_j_lof (s n : ℤ) (x : (k.obj n).obj (F.stage.obj s)) :
    (F.exactCouple k).j.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((k.obj z.2).obj (F.stage.obj z.1) : Type w)) (s, n) x) =
    DirectSum.lof R (ℤ × ℤ) (fun z => ((k.obj z.2).obj (F.quotient z.1) : Type w)) (s, n)
      (((k.obj n).map (F.proj s)).hom x) :=
  DirectSum.lmap_lof _ _ _

/-- Characterisation: `k` sends `x ∈ k_n(E_s/E_{s-1})` in summand `(s, n)` to
`∂x ∈ k_{n-1}(E_{s-1})` in summand `(s-1, n-1)`, with no sign. Fails under `k = -∂` or a wrong
summand shift.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem exactCouple_k_lof (s n : ℤ) (x : (k.obj n).obj (F.quotient s)) :
    (F.exactCouple k).k.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((k.obj z.2).obj (F.quotient z.1) : Type w)) (s, n) x) =
    DirectSum.lof R (ℤ × ℤ) (fun z => ((k.obj z.2).obj (F.stage.obj z.1) : Type w))
      (s - 1, n - 1) ((k.δ n (n - 1) (Int.sub_add_cancel n 1) _ _ ⟨F.step s⟩
        (F.isQuotient s)).hom x) := by
  erw [ModuleCat.hom_ofHom, LinearMap.comp_apply, DirectSum.lmap_lof, LinearEquiv.coe_coe,
    DirectSum.lequivCongrLeft_symm_lof]
  rfl

/-- Fails if page 1 is the
derived couple, or under a sign in `∂` or in the couple's `k`.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem atiyahHirzebruch_page_one_d_lof (n : ℤ) (x : (k.obj n).obj (F.quotient n)) :
    (((F.atiyahHirzebruch k).page 1).d () ()).hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((k.obj z.2).obj (F.quotient z.1) : Type w)) (n, n) x) =
    DirectSum.lof R (ℤ × ℤ) (fun z => ((k.obj z.2).obj (F.quotient z.1) : Type w))
      (n - 1, n - 1) (((F.cellularChains k).d n (n - 1)).hom x) := by
  rw [cellularChains_d]
  show (F.exactCouple k).j.hom ((F.exactCouple k).k.hom _) = _
  erw [exactCouple_k_lof]
  exact exactCouple_j_lof _ _ _ _ _

/-- Degenerate case: if every `E_s/E_{s-1}` is a zero spectrum, the `E¹` page of the AHSS is zero.
Fails if `E¹` is not `⨁ k_n(E_s/E_{s-1})`.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem atiyahHirzebruch_page_one_subsingleton (hQ : ∀ s, IsZero (F.quotient s)) :
    Subsingleton (((F.atiyahHirzebruch k).page 1).X ()) := by
  have (z : ℤ × ℤ) : Subsingleton ((k.obj z.2).obj (F.quotient z.1)) :=
    k.subsingleton_of_isZero _ (hQ _)
  show Subsingleton (⨁ z : ℤ × ℤ, ((k.obj z.2).obj (F.quotient z.1) : Type w))
  exact ⟨fun x y => DFinsupp.ext fun _ => Subsingleton.elim _ _⟩

/-- Characterisation: `E¹_{s,t}` contains `k_{s+t}(E_s/E_{s-1})` (the summand `(s, s + t)`).
Fails if the bigrading is shifted in total degree (`E¹_{s,t} = k_{s+t+1}(…)`).
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem standardBigrading_lof_mem (s t : ℤ) (x : (k.obj (s + t)).obj (F.quotient s)) :
    DirectSum.lof R (ℤ × ℤ) (fun z => ((k.obj z.2).obj (F.quotient z.1) : Type w)) (s, s + t) x ∈
      (F.standardBigrading k).gradeE (s, t) :=
  ⟨x, rfl⟩

/-- Characterisation: the bigrading of page `1` (`pageBigrading 0`) puts `k_{s+t}(E_s/E_{s-1})`
in `E¹_{s,t}`. Fails under a total-degree shift of the bigrading.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem pageBigrading_zero_lof_mem (s t : ℤ) (x : (k.obj (s + t)).obj (F.quotient s)) :
    DirectSum.lof R (ℤ × ℤ) (fun z => ((k.obj z.2).obj (F.quotient z.1) : Type w)) (s, s + t) x ∈
      (F.pageBigrading k 0).gradeE (s, t) :=
  ⟨x, rfl⟩

/-- Characterisation: `d^{n+1} = jk` maps `E^{n+1}_{s,t}` into `E^{n+1}_{s-(n+1),t+n}`, bidegree
`(-r, r - 1)` for `r = n + 1`. Fails if the page bigradings are not the derived ones.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem atiyahHirzebruch_d_bidegree (n : ℕ) (x : ℤ × ℤ) :
    ((F.pageBigrading k n).gradeE x).map ((F.exactCouple k).iterDerived n).differential.hom ≤
      (F.pageBigrading k n).gradeE (x + (-((n : ℤ) + 1), (n : ℤ))) := by
  rintro _ ⟨e, he, rfl⟩
  have h := (F.pageBigrading k n).map_j _ (Submodule.mem_map_of_mem
    ((F.pageBigrading k n).map_k x (Submodule.mem_map_of_mem he)))
  have hx : x + (-1, 0) + (-(n : ℤ), (n : ℤ)) = x + (-((n : ℤ) + 1), (n : ℤ)) :=
    Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)
  rw [hx] at h
  exact h

end CWFiltration

/-- The indexing set `{ℝ}` in `U = ℝ`. -/
noncomputable def lineIndexing : IndexingSet ℝ where
  carrier := {⊤}
  finiteDimensional_of_mem _ _ := inferInstance
  exists_le _ _ := ⟨⊤, rfl, le_top⟩

/-- The zero homology theory `k_n = 0`, `∂ = 0`, over `{ℝ}` with coefficients in `ℤ`: the
degenerate instance (no nonzero homology theory is constructed in the library). -/
noncomputable def zeroHomologyTheory : HomologyTheory.{0, 0, 0} lineIndexing ℤ where
  obj _ := (Functor.const _).obj (ModuleCat.of ℤ PUnit)
  δ _ _ _ _ _ _ _ _ _ _ := 0
  δ_naturality _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)
  exact_map_map _ _ _ _ _ _ _ _ := fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_map_δ _ _ _ _ _ _ _ _ _ _ := fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_δ_map _ _ _ _ _ _ _ _ _ _ := fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  map_cylinderInclusion _ _ _ := rfl
  bijective_toModule _ _ _ _ _ _ :=
    ⟨fun _ _ _ => DFinsupp.ext fun _ => Subsingleton.elim (α := PUnit) _ _,
      fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  isColimit_mapCocone _ _ _ _ _ :=
    ⟨{ desc := fun _ => 0
       fac := fun _ _ => (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _
       uniq := fun _ _ _ =>
         (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _ }⟩

end CoordinateFree.Spectrum

namespace CoordinateFree.Spectrum.CellModel

section OneMember

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Over a one-member indexing set, `W - V = V ∩ Vᗮ = 0`. -/
instance subsingleton_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
  obtain rfl := Subsingleton.elim V W
  refine ⟨fun a b => Subtype.ext ?_⟩
  have key : ∀ x : ↥(V.1 ⊓ V.1ᗮ), (x : U) = 0 := fun x =>
    (Submodule.mem_bot ℝ).1 ((Submodule.inf_orthogonal_eq_bot V.1) ▸ x.2)
  rw [key a, key b]

instance discrete_sphere_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- Over a one-member indexing set every prespectrum is a spectrum. -/
theorem isSpectrum_of_subsingleton {A : IndexingSet U} [Subsingleton A] (X : Prespectrum A) :
    Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- The prespectrum with every level the based space `(Z, z₀)`, `i_{V,W}(z, a) = z` for
`a ≠ ∞`. -/
def pointedPre (A : IndexingSet U) [Subsingleton A] {Z : Type} [TopologicalSpace Z]
    (z₀ : Z) : Prespectrum.{_, 0} A where
  space _ := Z
  base _ := z₀
  structureMap V W _ := ⟨fun p => p.2.elim z₀ fun _ => p.1,
    continuous_prod_of_discrete_right.2 fun a => by
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The spectrum with every level the based space `(Z, z₀)`. -/
def pointedSpectrum (A : IndexingSet U) [Subsingleton A] {Z : Type} [TopologicalSpace Z]
    (z₀ : Z) : Spectrum.{_, 0} A :=
  ⟨pointedPre A z₀, isSpectrum_of_subsingleton _⟩

section Smash

variable {Z : Type} [TopologicalSpace Z] (z₀ : Z) {X : Type} [TopologicalSpace X] (x₀ : X)

/-- A point of `Z × X` on the wedge `Z × {x₀} ∪ {z₀} × X`. -/
def IsWedge (p : Z × X) : Prop := p.1 = z₀ ∨ p.2 = x₀

/-- The relation collapsing the wedge to a point. -/
def smashSetoid : Setoid (Z × X) where
  r p q := p = q ∨ (IsWedge z₀ x₀ p ∧ IsWedge z₀ x₀ q)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun
        | .inl h => .inl h.symm
        | .inr h => .inr ⟨h.2, h.1⟩
      trans := fun
        | .inl rfl, h => h
        | h, .inl rfl => h
        | .inr h₁, .inr h₂ => .inr ⟨h₁.1, h₂.2⟩ }

/-- The smash product `Z ∧ X = Z × X / (Z ∨ X)`, with the quotient topology. -/
abbrev SmashSpace : Type := Quotient (smashSetoid z₀ x₀)

/-- The class of `(z, x)` in `Z ∧ X`. -/
def smashMk (p : Z × X) : SmashSpace z₀ x₀ := Quotient.mk _ p

omit [TopologicalSpace Z] [TopologicalSpace X] in
theorem smashMk_wedge {p q : Z × X} (hp : IsWedge z₀ x₀ p) (hq : IsWedge z₀ x₀ q) :
    smashMk z₀ x₀ p = smashMk z₀ x₀ q :=
  Quotient.sound (.inr ⟨hp, hq⟩)

/-- `E ∧ X` for the spectrum `E` with level `(Z, z₀)`: the spectrum with level `Z ∧ X`, the
unit `η` being the quotient map `Z × X → Z ∧ X`. -/
def smashOfPointed (A : IndexingSet U) [Subsingleton A] :
    SmashWithSpace (pointedSpectrum A z₀) x₀ where
  spectrum := pointedSpectrum A (smashMk z₀ x₀ (z₀, x₀))
  unit :=
    { map := fun _ => ⟨smashMk z₀ x₀, continuous_quotient_mk'⟩
      map_base_left := fun _ _ => smashMk_wedge z₀ x₀ (.inl rfl) (.inl rfl)
      map_base_right := fun _ _ => smashMk_wedge z₀ x₀ (.inr rfl) (.inl rfl)
      map_structureMap := fun V W h p x => by
        obtain ⟨z, a⟩ := p
        induction a using OnePoint.rec with
        | infty => exact smashMk_wedge z₀ x₀ (.inl rfl) (.inl rfl)
        | coe _ => rfl }
  universal Y g := by
    have resp : ∀ V (p q : Z × X), smashSetoid z₀ x₀ p q → g.map V p = g.map V q := by
      have hw : ∀ V (p : Z × X), IsWedge z₀ x₀ p → g.map V p = Y.obj.base V := by
        rintro V ⟨z, x⟩ (h | h)
        · exact (congrArg (fun z => g.map V (z, x)) h).trans (g.map_base_left V x)
        · exact (congrArg (fun x => g.map V (z, x)) h).trans (g.map_base_right V z)
      rintro V p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (hw V p hp).trans (hw V q hq).symm
    let F : Prespectrum.Hom (pointedSpectrum A (smashMk z₀ x₀ (z₀, x₀))).obj Y.obj :=
      { map := fun V => ⟨Quotient.lift (g.map V) (resp V),
          (g.map V).continuous.quotient_lift (resp V)⟩
        map_base := fun V => g.map_base_left V x₀
        map_structureMap := fun V W h p => by
          obtain ⟨q, a⟩ := p
          induction q using Quotient.ind with
          | _ p =>
          obtain ⟨z, x⟩ := p
          induction a using OnePoint.rec with
          | infty =>
            exact (g.map_base_left W x₀).trans (Y.obj.structureMap_infty V W h _).symm
          | coe a => exact g.map_structureMap V W h (z, OnePoint.some a) x }
    refine ⟨ObjectProperty.homMk F, fun V => rfl, fun f hf => ?_⟩
    refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun q => ?_))
    induction q using Quotient.ind with
    | _ p => exact DFunLike.congr_fun (hf V) p

end Smash

variable {A : IndexingSet U} [Subsingleton A]

theorem le_of_subsingleton (V W : A) : V.1 ≤ W.1 :=
  (congrArg Subtype.val (Subsingleton.elim V W)).le

/-- `Σ^∞_V X` is the spectrum with level `X`, the unit being `η_W(a, x) = x` for `a ≠ ∞`. -/
def shiftDesuspensionOfPointed {X : Type} [TopologicalSpace X] (x₀ : X) (V : A) :
    ShiftDesuspension V x₀ where
  spectrum := pointedSpectrum A x₀
  unit :=
    { map := fun W _ => ⟨fun p => p.1.elim x₀ fun _ => p.2,
        continuous_prod_of_discrete_left.2 fun a => by
          induction a using OnePoint.rec with
          | infty => exact continuous_const
          | coe _ => exact continuous_id⟩
      map_infty := fun _ _ _ => rfl
      map_base := fun _ _ p => by induction p using OnePoint.rec <;> rfl
      map_structureMap := fun _ _ _ _ _ _ _ => rfl }
  universal Y g := by
    have hg : ∀ W h (p : ↥(W.1 ⊓ V.1ᗮ)) x,
        g.map W h (OnePoint.some p, x) = g.map W (le_of_subsingleton V W) (OnePoint.some 0, x) :=
      fun W h p x => by rw [Subsingleton.elim p 0]
    let F : Prespectrum.Hom (pointedSpectrum A x₀).obj Y.obj :=
      { map := fun W => (g.map W (le_of_subsingleton V W)).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩
        map_base := fun W => g.map_base W _ _
        map_structureMap := fun W W' h p => by
          obtain ⟨x, a⟩ := p
          induction a using OnePoint.rec with
          | infty => exact (g.map_base W' _ _).trans (Y.obj.structureMap_infty W W' h _).symm
          | coe a =>
            exact (hg W' ((le_of_subsingleton V W).trans h) _ x).symm.trans
              (g.map_structureMap W W' (le_of_subsingleton V W) h 0 a x) }
    refine ⟨ObjectProperty.homMk F, fun W h => ContinuousMap.ext fun q => ?_, fun f hf => ?_⟩
    · obtain ⟨a, x⟩ := q
      induction a using OnePoint.rec with
      | infty => exact (g.map_base W _ _).trans (g.map_infty W h x).symm
      | coe a => exact (hg W h a x).symm
    · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun W =>
        ContinuousMap.ext fun x => ?_))
      exact DFunLike.congr_fun (hf W (le_of_subsingleton V W)) (OnePoint.some 0, x)

end OneMember

instance : Subsingleton lineIndexing :=
  ⟨fun V W => Subtype.ext (V.2.trans W.2.symm)⟩

/-- The member `ℝ` of `{ℝ}`. -/
def lineTop : lineIndexing := ⟨⊤, rfl⟩

theorem finrank_lineTop : Module.finrank ℝ lineTop.1 = 0 + 1 := by
  rw [show lineTop.1 = ⊤ from rfl, finrank_top, Module.finrank_self]

/-- The non-base point `0` of `S⁰`. -/
abbrev pt0 : Sphere 0 := ((0 : EuclideanSpace ℝ (Fin 0)) : Sphere 0)

/-- The cylinder `S⁰ ∧ I₊` (`I₊` based at `∞`) of the spectrum with level `S⁰` over `{ℝ}`. -/
def cylinderModel :
    SmashWithSpace.{0, 0, 0} (pointedSpectrum lineIndexing (∞ : Sphere 0)) (∞ : OnePoint I) :=
  smashOfPointed (∞ : Sphere 0) (∞ : OnePoint I) lineIndexing

/-- Test (non-instance of a constant homotopy): the two end inclusions `x ↦ [x, 0]` and
`x ↦ [x, 1]` of the cylinder `S⁰ ∧ I₊` differ (`[0, 0] ≠ [0, 1]`, both off the wedge). Fails if
`cylinderInclusion` ignores `t`, which would make homotopy invariance vacuous.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem cylinderInclusion_zero_ne_one :
    cylinderInclusion cylinderModel 0 ≠ cylinderInclusion cylinderModel 1 := by
  intro h
  have h' : smashMk (∞ : Sphere 0) (∞ : OnePoint I) (pt0, ((0 : I) : OnePoint I)) =
      smashMk (∞ : Sphere 0) (∞ : OnePoint I) (pt0, ((1 : I) : OnePoint I)) :=
    congrArg (fun f => f.hom.map lineTop pt0) h
  rcases Quotient.exact h' with h'' | ⟨h1 | h1, _⟩
  · exact zero_ne_one (congrArg Subtype.val (OnePoint.coe_injective (congrArg Prod.snd h'')))
  · exact OnePoint.coe_ne_infty _ h1
  · exact OnePoint.coe_ne_infty _ h1

/-- For every `t ∈ I`, the end inclusion `x ↦ [x, t]` of the cylinder `S⁰ ∧ I₊` is
injective at the level `ℝ` (`[0, t]` lies off the wedge, so it is not the basepoint `[∞, t]`).
Fails if `cylinderInclusion` passes through the basepoint or is constant.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem cylinderInclusion_injective (t : I) :
    Function.Injective ((cylinderInclusion cylinderModel t).hom.map lineTop) := by
  intro x y h
  have h' : smashMk (∞ : Sphere 0) (∞ : OnePoint I) (x, (t : OnePoint I)) =
      smashMk (∞ : Sphere 0) (∞ : OnePoint I) (y, (t : OnePoint I)) := h
  rcases Quotient.exact h' with h'' | ⟨hx | hx, hy | hy⟩
  · exact congrArg Prod.fst h''
  · exact hx.trans hy.symm
  all_goals exact absurd (by assumption) (OnePoint.coe_ne_infty _)

/-- The sphere spectrum `S⁻¹ = Σ^∞_ℝ S⁰` over `{ℝ}`: the spectrum with level `S⁰`. -/
def sphereNegOne : IntSphereSpectrum.{0, 0} lineIndexing (Int.negSucc 0) :=
  ⟨⟨(lineTop, 0), finrank_lineTop⟩, shiftDesuspensionOfPointed (∞ : Sphere 0) lineTop⟩

/-- The cone `CS⁻¹ = S⁻¹ ∧ I` (`I` based at `1`): the spectrum with level `S⁰ ∧ I`. -/
def coneNegOne : SmashWithSpace.{0, 0, 0} sphereNegOne.spectrum (1 : I) :=
  smashOfPointed (∞ : Sphere 0) (1 : I) lineIndexing

/-- The datum of the basic cell `S⁻¹ → CS⁻¹` (of dimension `0`). -/
def cellDatum : Σ q : ℤ, Σ S : IntSphereSpectrum.{0, 0} lineIndexing q,
    SmashWithSpace.{0, 0, 0} S.spectrum (1 : I) :=
  ⟨Int.negSucc 0, sphereNegOne, coneNegOne⟩

/-- The level `S⁰ ∧ I` of the cone. -/
abbrev ConeSpace : Type := SmashSpace (∞ : Sphere 0) (1 : I)

/-- The basepoint of `S⁰ ∧ I`. -/
def coneBase : ConeSpace := smashMk (∞ : Sphere 0) (1 : I) (∞, 1)

/-- The zero spectrum `*` over `{ℝ}`. -/
abbrev zeroSp : Spectrum.{0, 0} lineIndexing := unitSpectrum lineIndexing

theorem isZero_zeroSp : IsZero zeroSp := isZero_unitSpectrum lineIndexing

/-- Non-instance: the basic cell `S⁻¹ → CS⁻¹`, `x ↦ [x, 0]`, does not factor through `*` (the
point `[0, 0]` is off the wedge). Fails if the cell is `x ↦ [x, 1]` (the cone point).
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem basicCell_ne_zero :
    basicCell cellDatum ≠ isZero_zeroSp.from_ _ ≫ isZero_zeroSp.to_ _ := by
  intro h
  have h1 : smashMk (∞ : Sphere 0) (1 : I) (pt0, 0) = coneBase :=
    (congrArg (fun f => f.hom.map lineTop pt0) h).trans
      ((isZero_zeroSp.to_ coneNegOne.spectrum).hom.map_base lineTop)
  rcases Quotient.exact h1 with h4 | ⟨h4 | h4, _⟩
  · exact OnePoint.coe_ne_infty _ (congrArg Prod.fst h4)
  · exact OnePoint.coe_ne_infty _ h4
  · exact zero_ne_one (congrArg Subtype.val h4)

/-- The basic cell `S⁻¹ → CS⁻¹` is injective at the level `ℝ` (`S⁰ × {0}` meets the
wedge only at the basepoint). Fails if the cell is `x ↦ [x, 1]` (constant at the cone point).
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem basicCell_injective : Function.Injective ((basicCell cellDatum).hom.map lineTop) := by
  intro x y h
  have h' : smashMk (∞ : Sphere 0) (1 : I) (x, 0) = smashMk (∞ : Sphere 0) (1 : I) (y, 0) := h
  rcases Quotient.exact h' with h'' | ⟨hx | hx, hy | hy⟩
  · exact congrArg Prod.fst h''
  · exact hx.trans hy.symm
  · exact absurd (congrArg Subtype.val hy) zero_ne_one
  · exact absurd (congrArg Subtype.val hx) zero_ne_one
  · exact absurd (congrArg Subtype.val hx) zero_ne_one

/-- A point of `S⁰ ∧ I` collapsed in `CS⁻¹/S⁻¹`: the basepoint or a point `[x, 0]`. -/
def IsCollapsed (c : ConeSpace) : Prop :=
  c = coneBase ∨ ∃ x : Sphere 0, c = smashMk (∞ : Sphere 0) (1 : I) (x, 0)

/-- The relation collapsing the image of `S⁰` (and the basepoint) to a point. -/
def cofiberSetoid : Setoid ConeSpace where
  r c d := c = d ∨ (IsCollapsed c ∧ IsCollapsed d)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun
        | .inl h => .inl h.symm
        | .inr h => .inr ⟨h.2, h.1⟩
      trans := fun
        | .inl rfl, h => h
        | h, .inl rfl => h
        | .inr h₁, .inr h₂ => .inr ⟨h₁.1, h₂.2⟩ }

/-- The level `(S⁰ ∧ I)/S⁰` of `CS⁻¹/S⁻¹`, with the quotient topology. -/
abbrev CofiberSpace : Type := Quotient cofiberSetoid

/-- The cofibre `CS⁻¹/S⁻¹` over `{ℝ}`: the spectrum with level `(S⁰ ∧ I)/S⁰`. -/
def sphereCofiber : Spectrum.{0, 0} lineIndexing :=
  pointedSpectrum lineIndexing (Quotient.mk cofiberSetoid coneBase)

/-- The projection `CS⁻¹ → CS⁻¹/S⁻¹`. -/
def coneProj : coneNegOne.spectrum ⟶ sphereCofiber :=
  ObjectProperty.homMk
    { map := fun _ => ⟨Quotient.mk cofiberSetoid, continuous_quotient_mk'⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ p => by
        obtain ⟨c, a⟩ := p
        induction a using OnePoint.rec <;> rfl }

/-- The inclusion `* → CS⁻¹/S⁻¹`. -/
abbrev zeroToCofiber : zeroSp ⟶ sphereCofiber := isZero_zeroSp.to_ sphereCofiber

/-- The map `CS⁻¹/S⁻¹ → Y` induced by a cocone `* → Y ← CS⁻¹` under `* ← S⁻¹ → CS⁻¹`. -/
def cofiberDesc (s : PushoutCocone (isZero_zeroSp.from_ sphereNegOne.spectrum)
    (basicCell cellDatum)) : sphereCofiber ⟶ s.pt :=
  have resp : ∀ V (c d : ConeSpace), cofiberSetoid c d →
      s.inr.hom.map V c = s.inr.hom.map V d := by
    have hc : ∀ V (c : ConeSpace), IsCollapsed c → s.inr.hom.map V c = s.pt.obj.base V := by
      rintro V c (rfl | ⟨x, rfl⟩)
      · exact s.inr.hom.map_base V
      · obtain rfl := Subsingleton.elim V lineTop
        exact (congrArg (fun f => f.hom.map lineTop x) s.condition).symm.trans
          (s.inl.hom.map_base lineTop)
    rintro V c d (rfl | ⟨hc₁, hc₂⟩)
    · rfl
    · exact (hc V c hc₁).trans (hc V d hc₂).symm
  ObjectProperty.homMk
    { map := fun V => ⟨Quotient.lift (s.inr.hom.map V) (resp V),
        (s.inr.hom.map V).continuous.quotient_lift (resp V)⟩
      map_base := fun V => s.inr.hom.map_base V
      map_structureMap := fun V W h p => by
        obtain ⟨q, a⟩ := p
        induction q using Quotient.ind with
        | _ c =>
        induction a using OnePoint.rec with
        | infty => exact (s.inr.hom.map_base W).trans (s.pt.obj.structureMap_infty V W h _).symm
        | coe a => exact s.inr.hom.map_structureMap V W h (c, OnePoint.some a) }

/-- Maps out of `CS⁻¹/S⁻¹` agreeing after the projection `CS⁻¹ → CS⁻¹/S⁻¹` agree. -/
theorem coneProj_hom_ext {Z : Spectrum.{0, 0} lineIndexing} (φ₁ φ₂ : sphereCofiber ⟶ Z)
    (h : coneProj ≫ φ₁ = coneProj ≫ φ₂) : φ₁ = φ₂ := by
  refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext fun q => ?_))
  induction q using Quotient.ind with
  | _ c => exact congrArg (fun f => f.hom.map V c) h

/-- `CS⁻¹/S⁻¹` is the strict pushout of `* ← S⁻¹ → CS⁻¹`. -/
theorem isPushout_cofiber :
    IsPushout (isZero_zeroSp.from_ sphereNegOne.spectrum) (basicCell cellDatum)
      zeroToCofiber coneProj := by
  have w : isZero_zeroSp.from_ sphereNegOne.spectrum ≫ zeroToCofiber =
      basicCell cellDatum ≫ coneProj := by
    refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun x => ?_))
    obtain rfl := Subsingleton.elim V lineTop
    exact (zeroToCofiber.hom.map_base lineTop).trans
      (Quotient.sound (.inr ⟨.inl rfl, .inr ⟨x, rfl⟩⟩))
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w cofiberDesc (fun _ => isZero_zeroSp.eq_of_src _ _)
    (fun _ => ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ =>
      ContinuousMap.ext fun _ => rfl))) fun s m _ hr => coneProj_hom_ext _ _ ?_⟩⟩
  exact hr.trans (ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ =>
    ContinuousMap.ext fun _ => rfl)))

/-- Test (a non-degenerate quotient): the projection `CS⁻¹ → CS⁻¹/S⁻¹` exhibits the cofibre
`CS⁻¹/S⁻¹` (not a zero spectrum) as the quotient of the basic cell `S⁻¹ → CS⁻¹`. Fails if
`IsQuotient` admits only zero quotients, or is not a pushout square (its proof is the pushout).
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem isQuotient_basicCell : IsQuotient (basicCell cellDatum) coneProj :=
  ⟨zeroSp, isZero_zeroSp, isPushout_cofiber.flip⟩

/-- The point `[0, 1/2]` of `S⁰ ∧ I` is not collapsed in `CS⁻¹/S⁻¹`. -/
theorem half_ne_coneBase :
    Quotient.mk cofiberSetoid (smashMk (∞ : Sphere 0) (1 : I) (pt0, ⟨1 / 2, by norm_num,
      by norm_num⟩)) ≠ Quotient.mk cofiberSetoid coneBase := by
  have hw : ¬ IsWedge (∞ : Sphere 0) (1 : I) (pt0, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
    rintro (h | h)
    · exact OnePoint.coe_ne_infty _ h
    · exact absurd (congrArg Subtype.val h) (by norm_num)
  intro h5
  rcases Quotient.exact h5 with hc | ⟨hc | ⟨x, hc⟩, _⟩
  · rcases Quotient.exact hc with hc | ⟨hc, _⟩
    · exact OnePoint.coe_ne_infty _ (congrArg Prod.fst hc)
    · exact hw hc
  · rcases Quotient.exact hc with hc | ⟨hc, _⟩
    · exact OnePoint.coe_ne_infty _ (congrArg Prod.fst hc)
    · exact hw hc
  · rcases Quotient.exact hc with hc | ⟨hc, _⟩
    · exact absurd (congrArg (fun p => (p.2 : ℝ)) hc) (by norm_num)
    · exact hw hc

/-- The projection `CS⁻¹ → CS⁻¹/S⁻¹` does not factor through `*`. -/
theorem comp_zeroToCofiber_ne_coneProj (a : coneNegOne.spectrum ⟶ zeroSp) :
    a ≫ zeroToCofiber ≠ coneProj := fun h =>
  half_ne_coneBase ((congrArg (fun f => f.hom.map lineTop (smashMk (∞ : Sphere 0) (1 : I)
    (pt0, ⟨1 / 2, by norm_num, by norm_num⟩))) h).symm.trans (zeroToCofiber.hom.map_base lineTop))

/-- `CS⁻¹/S⁻¹` is not a zero spectrum. -/
theorem not_isZero_sphereCofiber : ¬ IsZero sphereCofiber := fun h =>
  comp_zeroToCofiber_ne_coneProj (isZero_zeroSp.from_ _) (h.eq_of_tgt _ _)

/-- The stages: `E_n = *` for `n < 0`, `E_n = CS⁻¹/S⁻¹` for `n ≥ 0`. -/
def stageObj : ℤ → Spectrum.{0, 0} lineIndexing
  | .ofNat _ => sphereCofiber
  | .negSucc _ => zeroSp

theorem not_ofNat_le_negSucc (a b : ℕ) : ¬ Int.ofNat a ≤ Int.negSucc b := by
  intro h
  have h₁ := Int.negSucc_lt_zero b
  have h₂ : (0 : ℤ) ≤ Int.ofNat a := Int.natCast_nonneg a
  omega

/-- The inclusions `E_m → E_n`. -/
def stageMap : ∀ m n : ℤ, m ≤ n → (stageObj m ⟶ stageObj n)
  | .ofNat _, .ofNat _, _ => 𝟙 _
  | .negSucc _, .negSucc _, _ => 𝟙 _
  | .negSucc _, .ofNat _, _ => zeroToCofiber
  | .ofNat a, .negSucc b, h => absurd h (not_ofNat_le_negSucc a b)

/-- The filtration `n ↦ E_n`. -/
def stage : ℤ ⥤ Spectrum.{0, 0} lineIndexing where
  obj := stageObj
  map f := stageMap _ _ (leOfHom f)
  map_id n := by cases n <;> rfl
  map_comp {m n l} f g := by
    have hmn := leOfHom f
    have hnl := leOfHom g
    cases m <;> cases n <;> cases l <;>
      first
      | exact absurd hmn (not_ofNat_le_negSucc _ _)
      | exact absurd hnl (not_ofNat_le_negSucc _ _)
      | exact (Category.comp_id _).symm

/-- The inclusions `E_n → E`. -/
def inclApp : ∀ n : ℤ, stage.obj n ⟶ sphereCofiber
  | .ofNat _ => 𝟙 _
  | .negSucc _ => zeroToCofiber

/-- The cocone `E_n → E`. -/
def incl : stage ⟶ (Functor.const ℤ).obj sphereCofiber where
  app := inclApp
  naturality {m n} f := by
    have hmn := leOfHom f
    cases m <;> cases n <;>
      first
      | exact absurd hmn (not_ofNat_le_negSucc _ _)
      | exact (Category.id_comp _).trans (Category.comp_id _).symm
      | exact Category.comp_id _

/-- `E = colim E_n`: the filtration is constant from stage `0` on. -/
def isColimitIncl : IsColimit (Cocone.mk sphereCofiber incl) where
  desc s := s.ι.app 0
  fac s j := by
    cases j with
    | ofNat k =>
      refine (Category.id_comp _).trans ?_
      rw [← s.w (homOfLE (Int.natCast_nonneg k) : (0 : ℤ) ⟶ Int.ofNat k)]
      exact Category.id_comp _
    | negSucc k => exact s.w (homOfLE (Int.negSucc_lt_zero k).le : Int.negSucc k ⟶ 0)
  uniq s m hm := (Category.id_comp m).symm.trans (hm 0)

/-- Attaching the cell `S⁻¹ → CS⁻¹` to `*`, giving `CS⁻¹/S⁻¹`. -/
def attachCell : HomotopicalAlgebra.AttachCells.{0} (basicCell (A := lineIndexing))
    zeroToCofiber where
  ι := PUnit
  π _ := cellDatum
  cofan₁ := Cofan.mk sphereNegOne.spectrum fun _ => 𝟙 _
  cofan₂ := Cofan.mk coneNegOne.spectrum fun _ => 𝟙 _
  isColimit₁ := Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit)
    (fun _ _ => Category.id_comp _) (fun _ m hm => (Category.id_comp m).symm.trans (hm _))
  isColimit₂ := Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit)
    (fun _ _ => Category.id_comp _) (fun _ m hm => (Category.id_comp m).symm.trans (hm _))
  m := basicCell cellDatum
  hm _ := (Category.id_comp _).trans (Category.comp_id _).symm
  g₁ := isZero_zeroSp.from_ sphereNegOne.spectrum
  g₂ := coneProj
  isPushout := isPushout_cofiber

/-- The cell structure of `CS⁻¹/S⁻¹` from `*`: the basic cell `S⁻¹ → CS⁻¹` attached in round
`0`. -/
def cellStructure : HomotopicalAlgebra.RelativeCellComplex.{0}
    (fun _ : ℕ => basicCell (A := lineIndexing)) zeroToCofiber :=
  relativeCellComplexOfAttachCells attachCell

/-- Attaching the one basic cell `S⁻¹ → CS⁻¹` to `*` is a relative basic-cell complex.
Fails if cell attachments are only the isomorphisms.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem isCellAttachment_zeroToCofiber : IsCellAttachment zeroToCofiber := ⟨cellStructure⟩

theorem isIso_stageMap : ∀ (m n : ℤ) (h : m ≤ n), 0 ≤ m ∨ n < 0 → IsIso (stageMap m n h)
  | .ofNat _, .ofNat _, _, _ => inferInstanceAs (IsIso (𝟙 _))
  | .negSucc _, .negSucc _, _, _ => inferInstanceAs (IsIso (𝟙 _))
  | .negSucc b, .ofNat a, _, h => by
    have h₁ := Int.negSucc_lt_zero b
    have h₂ : (0 : ℤ) ≤ Int.ofNat a := Int.natCast_nonneg a
    omega
  | .ofNat a, .negSucc b, h, _ => absurd h (not_ofNat_le_negSucc a b)

theorem isIso_stage_map (n : ℤ) (hn : n ≠ 0) :
    IsIso (stage.map (homOfLE (by omega : n - 1 ≤ n))) :=
  isIso_stageMap _ _ _ (by omega)

/-- The quotients `E_n/E_{n-1}`: `CS⁻¹/S⁻¹` at `n = 0`, `*` elsewhere. -/
def quotientObj : ℤ → Spectrum.{0, 0} lineIndexing
  | .ofNat 0 => sphereCofiber
  | _ => zeroSp

/-- The projections `E_n → E_n/E_{n-1}`. -/
def projMap : ∀ n : ℤ, stage.obj n ⟶ quotientObj n
  | .ofNat 0 => 𝟙 _
  | .ofNat (_ + 1) => isZero_zeroSp.from_ _
  | .negSucc _ => isZero_zeroSp.from_ _

theorem isQuotient_of_isIso {X Y : Spectrum.{0, 0} lineIndexing} (φ : X ⟶ Y) [IsIso φ]
    (p : Y ⟶ zeroSp) : IsQuotient φ p := by
  have : IsIso (isZero_zeroSp.to_ zeroSp) :=
    ⟨⟨isZero_zeroSp.to_ _, isZero_zeroSp.eq_of_src _ _, isZero_zeroSp.eq_of_src _ _⟩⟩
  exact ⟨zeroSp, isZero_zeroSp, IsPushout.of_horiz_isIso ⟨isZero_zeroSp.eq_of_tgt _ _⟩⟩

/-- The steps `E_{n-1} → E_n`: the cell attached at `n = 0`, isomorphisms elsewhere. -/
def stepComplex : ∀ n : ℤ, HomotopicalAlgebra.RelativeCellComplex.{0}
    (fun _ : ℕ => basicCell (A := lineIndexing)) (stage.map (homOfLE (by omega : n - 1 ≤ n)))
  | .ofNat 0 => relativeCellComplexOfAttachCells attachCell
  | .ofNat (k + 1) =>
    have := isIso_stage_map (Int.ofNat (k + 1)) (Int.natCast_ne_zero.2 k.succ_ne_zero)
    relativeCellComplexOfAttachCells (attachCellsOfIsIso _)
  | .negSucc k =>
    have := isIso_stage_map (Int.negSucc k) (Int.negSucc_ne_zero k)
    relativeCellComplexOfAttachCells (attachCellsOfIsIso _)

theorem isQuotient_step : ∀ n : ℤ,
    IsQuotient (stage.map (homOfLE (by omega : n - 1 ≤ n))) (projMap n)
  | .ofNat 0 => by
    have hZ : IsZero (stage.obj (Int.ofNat 0 - 1)) := isZero_zeroSp
    have : IsIso (isZero_zeroSp.from_ (stage.obj (Int.ofNat 0 - 1))) :=
      ⟨⟨isZero_zeroSp.to_ _, hZ.eq_of_src _ _, isZero_zeroSp.eq_of_src _ _⟩⟩
    have : IsIso (projMap (Int.ofNat 0)) := inferInstanceAs (IsIso (𝟙 _))
    exact ⟨zeroSp, isZero_zeroSp, IsPushout.of_vert_isIso ⟨hZ.eq_of_src _ _⟩⟩
  | .ofNat (k + 1) =>
    have := isIso_stage_map (Int.ofNat (k + 1)) (Int.natCast_ne_zero.2 k.succ_ne_zero)
    isQuotient_of_isIso _ _
  | .negSucc k =>
    have := isIso_stage_map (Int.negSucc k) (Int.negSucc_ne_zero k)
    isQuotient_of_isIso _ _

/-- The one cell of `cellStructure`, attached in round `0`. -/
def theCell : cellStructure.Cells := ⟨0, not_isMax 0, PUnit.unit⟩

theorem mem_stage_cell (γ : cellStructure.Cells) :
    ∃ n₀ : ℤ, ∀ n : ℤ, (∃ a, a ≫ incl.app n = γ.ι) ↔ n₀ ≤ n := by
  rcases γ with ⟨(_ | j), hj, c⟩
  · refine ⟨0, fun n => ?_⟩
    change (∃ a : coneNegOne.spectrum ⟶ _, a ≫ incl.app n = (𝟙 _ ≫ coneProj) ≫ 𝟙 _) ↔ 0 ≤ n
    rw [Category.id_comp, Category.comp_id]
    cases n with
    | ofNat k => exact iff_of_true ⟨coneProj, Category.comp_id _⟩ (Int.natCast_nonneg k)
    | negSucc k =>
      refine iff_of_false (fun ⟨a, ha⟩ => comp_zeroToCofiber_ne_coneProj a ha) fun h => ?_
      have := Int.negSucc_lt_zero k
      omega
  · exact PEmpty.elim c

/-- The CW filtration of `CS⁻¹/S⁻¹` with one `0`-cell (alias `cw`): `E_n = *` for `n < 0` and
`E_n = CS⁻¹/S⁻¹` for `n ≥ 0`, the basic cell `S⁻¹ → CS⁻¹` attached at stage `0`. -/
def sphereCW : CWFiltration sphereCofiber where
  zero := zeroSp
  isZero_zero := isZero_zeroSp
  cells := cellStructure
  stage := stage
  incl := incl
  isColimit := isColimitIncl
  mono_incl
    | .ofNat _ => inferInstanceAs (Mono (𝟙 _))
    | .negSucc _ => isZero_zeroSp.mono _
  mem_stage := mem_stage_cell
  hom_ext n _ φ₁ φ₂ h := by
    cases n with
    | ofNat k =>
      refine coneProj_hom_ext φ₁ φ₂ (h theCell coneProj ?_)
      change coneProj ≫ 𝟙 _ = (𝟙 _ ≫ coneProj) ≫ 𝟙 _
      rw [Category.id_comp]
    | negSucc k => exact isZero_zeroSp.eq_of_src _ _
  step := stepComplex
  quotient := quotientObj
  proj := projMap
  isQuotient := isQuotient_step

/-- The CW filtration of the spectrum `CS⁻¹/S⁻¹` (level `(S⁰ ∧ I)/S⁰ ≅ S¹`) over the one-member
indexing set `{ℝ}` (not an LMS universe containing `R^∞`) with one `0`-cell. -/
def cw : CWFiltration sphereCofiber := sphereCW

/-- The identity map of the one-cell CW filtration `cw` of `CS⁻¹/S⁻¹` over `{ℝ}`. -/
def cwId : CWFiltration.Hom cw cw := CWFiltration.Hom.id cw

/-- Non-example: the collapse of `cw` through `*` is a map of filtrations whose map of `0`-th
stages is not a monomorphism. Fails if `CWFiltration.Hom` requires the stage maps to be
monomorphisms.
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem exists_hom_not_mono : ∃ φ : CWFiltration.Hom cw cw, ¬ Mono (φ.stage.app 0) := by
  have z := isZero_zeroSp
  refine ⟨{ stage := { app := fun n => z.from_ _ ≫ z.to_ _
                       naturality := fun m n f => ?_ }
            quotient := fun n => z.from_ _ ≫ z.to_ _
            proj_comp := fun n => ?_ }, fun h => ?_⟩
  · simpa only [Category.assoc] using
      comp_eq_comp_of_isZero z z (cw.stage.map f ≫ z.from_ _) (z.to_ _) (z.from_ _)
        (z.to_ _ ≫ cw.stage.map f)
  · simpa only [Category.assoc] using
      comp_eq_comp_of_isZero z z (cw.proj n ≫ z.from_ _) (z.to_ _) (z.from_ _)
        (z.to_ _ ≫ cw.proj n)
  · have h' : Mono (z.from_ sphereCofiber ≫ z.to_ sphereCofiber) := h
    have : Mono (z.from_ sphereCofiber) := mono_of_mono _ (z.to_ sphereCofiber)
    exact not_isZero_sphereCofiber (z.of_iso ⟨z.from_ _, z.to_ _,
      (cancel_mono (z.from_ _)).1 (z.eq_of_tgt _ _), z.eq_of_src _ _⟩)

section Computation

variable {R : Type w} [CommRing R] (k : HomologyTheory.{0, 0, w} lineIndexing R)

theorem isZero_cw_quotient (n : ℤ) (hn : n ≠ 0) : IsZero (cw.quotient n) := by
  rcases n with (_ | n) | n
  · exact absurd rfl hn
  · exact isZero_zeroSp
  · exact isZero_zeroSp

/-- On the one-cell filtration, `C_n(cw; k) = 0` for every `n ≠ 0` and every `k` (the one
cell is attached at stage `0`). Fails if `C_n` is `k_n(E_n)` (the stage, nonzero for `n > 0`).
Catalogue: ht-def-cellular-chain-complex-3. -/
theorem cellularChains_X_subsingleton_of_ne_zero (n : ℤ) (hn : n ≠ 0) :
    Subsingleton ((cw.cellularChains k).X n) :=
  k.subsingleton_of_isZero n (isZero_cw_quotient n hn)

/-- On the one-cell filtration, `d¹ = 0` on the `E¹` page of the AHSS for every `k`: `E¹`
is the column `s = 0`, and `d¹` goes to the column `s = -1`. Fails if `d¹` does not lower the
filtration degree by one.
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
theorem atiyahHirzebruch_page_one_d_eq_zero : ((cw.atiyahHirzebruch k).page 1).d () () = 0 := by
  have key : (cw.exactCouple k).j.hom ∘ₗ (cw.exactCouple k).k.hom = 0 := by
    refine DirectSum.linearMap_ext R
      (M := fun z : ℤ × ℤ => ((k.obj z.2).obj (cw.quotient z.1) : Type w)) fun z => ?_
    refine LinearMap.ext fun x => ?_
    obtain ⟨s, n⟩ := z
    change (cw.exactCouple k).j.hom ((cw.exactCouple k).k.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z : ℤ × ℤ => ((k.obj z.2).obj (cw.quotient z.1) : Type w)) (s, n) x)) = 0
    erw [CWFiltration.exactCouple_k_lof, CWFiltration.exactCouple_j_lof]
    by_cases hs : s = 0
    · subst hs
      have := k.subsingleton_of_isZero (n - 1) (isZero_cw_quotient (0 - 1) (by omega))
      rw [Subsingleton.elim (((k.obj (n - 1)).map (cw.proj (0 - 1))).hom _) 0, map_zero]
      rfl
    · have := k.subsingleton_of_isZero n (isZero_cw_quotient s hs)
      rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
      rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  show (cw.exactCouple k).j.hom ((cw.exactCouple k).k.hom x) = 0
  exact LinearMap.congr_fun key x

end Computation

end CoordinateFree.Spectrum.CellModel
