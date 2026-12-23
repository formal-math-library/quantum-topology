import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.Bridge.Proofs.HigherBord.Families.Topological
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Restriction

/-!
# Smooth tuples over extended simplices

A tuple of disjoint bordisms over an extended simplex is a tuple of families over it; the
conversion is injective and turns the change of parameters into the pullback. A tuple of families
comes from such a tuple exactly when its intervals are smooth and its members are submanifolds of
`ℝ^r × ℝ^d × |Δ^l|_e` submersed onto the extended simplex.

## Main definitions

* `HigherBord.StablePBordTuple.toFamily`: the tuple of families of a tuple of bordisms.
* `HigherBord.ParamFamily.IsSmooth`: the tuples that come from tuples of bordisms.

## Main results

* `HigherBord.ParamFamily.isSmooth_of_submersion`: the criterion.
-/

open CategoryTheory Set Filter Canon Canon.Bordism

namespace HigherBord

variable {r n d m l l' : ℕ} {k : Fin d → ℕ}

/-- The grid of smooth families of intervals. -/
noncomputable def ParamGrid.ofIntSimplex (I : ∀ i : Fin d, IntSimplex (k i) l) :
    ParamGrid k (ExtSimplex l) where
  lo i j := ⟨(I i).a j, continuous_of_isSmooth ((I i).smooth_a j)⟩
  hi i j := ⟨(I i).b j, continuous_of_isSmooth ((I i).smooth_b j)⟩
  lo_lt_hi i j s := (I i).lt j s
  monotone_lo i _ := fun a b h ↦ (I i).a_mono a b h _
  monotone_hi i _ := fun a b h ↦ (I i).b_mono a b h _

theorem mem_box_ofIntSimplex {I : ∀ i : Fin d, IntSimplex (k i) l}
    {q : (Fin d → ℝ) × ExtSimplex l} : q ∈ (ParamGrid.ofIntSimplex I).box ↔ q ∈ boxFamily I :=
  Iff.rfl

/-- A subset of `ℝ^∞ × ℝ^d × |Δ^l|_e`, regarded in the trivial bundle with fibre
`ℝ^∞ × ℝ^d`. -/
def paramBundle (A : Set (TotalInf d l)) : Set (Canon.Bordism.Ambient d × ExtSimplex l) :=
  {p | (p.1.1, p.1.2, p.2) ∈ A}

theorem paramBundle_injective : Function.Injective (paramBundle (d := d) (l := l)) :=
  fun _ _ h ↦ Set.ext fun x ↦ Set.ext_iff.1 h ((x.1, x.2.1), x.2.2)

theorem paramIncl_preimage_paramBundle (M : Set (Total r d l)) :
    paramIncl r ⁻¹' paramBundle (Total.toInf '' M) = bundleSet M := by
  ext q
  constructor
  · rintro ⟨x, hx, hxq⟩
    obtain rfl : x = (q.1.1, q.1.2, q.2) := Total.toInf_injective hxq
    exact hx
  · exact fun hq ↦ ⟨_, hq, rfl⟩

theorem eq_zero_of_mem_paramBundle {M : Set (Total r d l)}
    {p : Canon.Bordism.Ambient d × ExtSimplex l} (hp : p ∈ paramBundle (Total.toInf '' M))
    {j : ℕ} (hj : r ≤ j) : p.1.1 j = 0 := by
  obtain ⟨x, -, hx⟩ := hp
  rw [← congrFun (congrArg Prod.fst hx) j]
  exact dif_neg (not_lt.2 hj)

/-- The point of `ℝ^r × ℝ^d × |Δ^l|_e` under a point of a family in the first `r`
coordinates. -/
theorem continuous_toTotal : Continuous fun p : Canon.Bordism.Ambient d × ExtSimplex l ↦
    ((fun i : Fin r ↦ p.1.1 i, p.1.2, p.2) : Total r d l) :=
  (continuous_pi fun i : Fin r ↦ (continuous_apply (i : ℕ)).comp
    (continuous_fst.comp continuous_fst)).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

/-- A simplex of embedded bordisms is a family over the extended simplex. -/
theorem isParamFamilyIn_paramBundle (σ : PBordSimplex r n d k l) :
    IsParamFamilyIn n r (ParamGrid.ofIntSimplex σ.I) (paramBundle (Total.toInf '' σ.M)) where
  mem_box p := by
    rintro ⟨x, hx, hxp⟩
    have h2 : x.2 = (p.1.2, p.2) := congrArg Prod.snd hxp
    exact mem_box_ofIntSimplex.2 (h2 ▸ σ.subset_box x hx : (p.1.2, p.2) ∈ boxFamily σ.I)
  eq_zero _ hp _ hj := eq_zero_of_mem_paramBundle hp hj
  isFibrewiseSubmanifold := by
    rw [paramIncl_preimage_paramBundle]
    exact isFibrewiseSubmanifold_of_submersion σ.submersion
  isClosed p hp hpbox := by
    have hM : ∀ q ∈ paramBundle (Total.toInf '' σ.M),
        ((fun i : Fin r ↦ q.1.1 i, q.1.2, q.2) : Total r d l) ∈ σ.M := fun q hq ↦ by
      obtain ⟨v, rfl⟩ := exists_paramIncl fun j hj ↦ eq_zero_of_mem_paramBundle hq hj
      have hv : v ∈ paramIncl r ⁻¹' paramBundle (Total.toInf '' σ.M) := hq
      rw [paramIncl_preimage_paramBundle] at hv
      simpa [paramIncl, bundleSet] using hv
    have hpz : ∀ j, r ≤ j → p.1.1 j = 0 := fun j hj ↦
      closure_minimal (fun q hq ↦ eq_zero_of_mem_paramBundle hq hj)
        (isClosed_eq ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
          continuous_const) hp
    refine ⟨_, σ.isClosed _ (map_mem_closure continuous_toTotal hp hM)
      (mem_box_ofIntSimplex.1 hpbox), Prod.ext (funext fun j ↦ ?_) rfl⟩
    by_cases hj : j < r
    · exact dif_pos hj
    · exact (dif_neg hj).trans (hpz j (not_lt.1 hj)).symm
  bounded := by
    obtain ⟨C, hC⟩ := σ.isBounded.exists_norm_le
    refine (Bornology.forall_isBounded_image_eval_iff).1 fun j ↦ ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max C 0)).subset ?_
    rintro _ ⟨_, ⟨p, ⟨x, hx, hxp⟩, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hj : extendZero r x.1 j = p.1.1 j := congrFun (congrArg Prod.fst hxp) j
    show ‖p.1.1 j‖ ≤ max C 0
    rw [← hj]
    unfold extendZero
    split_ifs with h
    · exact (norm_le_pi_norm x.1 _).trans ((hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _))
    · simp
  submersive p hp i j hij w := by
    obtain ⟨q, rfl⟩ := exists_paramIncl fun j hj ↦ eq_zero_of_mem_paramBundle hp hj
    have hq : q ∈ paramIncl r ⁻¹' paramBundle (Total.toInf '' σ.M) := hp
    rw [paramIncl_preimage_paramBundle] at hq
    set x : Total r d l := (q.1.1, q.1.2, q.2)
    have hx : x ∈ σ.M := hq
    obtain ⟨-, c, F, -, hF, -, hsub⟩ := σ.cut_submersive i j x hx hij.1 hij.2
    obtain ⟨e, he, hew⟩ := hsub (fun j ↦ w j.1, 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have he2 : e.2.2 = 0 := congrArg Prod.snd hew
    have hev : (e.1, e.2.1) ∈ verticalSpace σ.M x := by
      show _ ∈ Submodule.comap _ _
      rw [Submodule.mem_comap, tangentSpace_eq_ker hF ⟨x, hx, rfl⟩]
      show fderiv ℝ F x.toAmbient (e.1, e.2.1, 0) = 0
      rw [show ((e.1, e.2.1, 0) : Ambient r d l) = e from Prod.ext rfl (Prod.ext rfl he2.symm)]
      exact he
    refine ⟨inclLinear d r (e.1, e.2.1), ?_, fun j' hj' ↦ ?_⟩
    · rw [paramTangent_paramIncl (fun _ h _ hj ↦ eq_zero_of_mem_paramBundle h hj) q]
      refine Submodule.mem_map_of_mem ?_
      have hset : {v | (v, q.2) ∈ paramIncl r ⁻¹' paramBundle (Total.toInf '' σ.M)} =
          {v | (v, x.2.2) ∈ bundleSet σ.M} := by
        rw [paramIncl_preimage_paramBundle]
      rw [hset]
      exact (span_tangentConeAt_eq_verticalSpace hx (σ.submersion x hx)).ge hev
    · exact congrFun (congrArg Prod.fst hew) ⟨j', hj'⟩

/-- The tuple of families of a tuple of disjoint bordisms. -/
noncomputable def StablePBordTuple.toFamily (p : StablePBordTuple n d m k l) :
    ParamFamily n d m k (ExtSimplex l) where
  grid := ParamGrid.ofIntSimplex p.1.1
  part β := paramBundle (p.1.2 β)
  isFamily β := by
    obtain ⟨r, h⟩ := p.2.1
    obtain ⟨σ, hI, hM⟩ := h β
    rw [← hI, ← hM]
    exact ⟨r, isParamFamilyIn_paramBundle σ⟩
  disjoint _ _ h := (p.2.2 h).preimage fun q : Canon.Bordism.Ambient d × ExtSimplex l ↦
    (q.1.1, q.1.2, q.2)

theorem StablePBordTuple.toFamily_injective :
    Function.Injective (StablePBordTuple.toFamily (n := n) (d := d) (m := m) (k := k) (l := l)) :=
  fun p p' h ↦ by
  refine Subtype.ext (Prod.ext (funext fun i ↦ IntSimplex.ext ?_ ?_) ?_)
  · funext j
    exact congrArg (fun F : ParamFamily n d m k (ExtSimplex l) ↦ (F.grid.lo i j : _ → ℝ)) h
  · funext j
    exact congrArg (fun F : ParamFamily n d m k (ExtSimplex l) ↦ (F.grid.hi i j : _ → ℝ)) h
  · funext β
    exact paramBundle_injective (congrFun (congrArg ParamFamily.part h) β)

/-- The change of parameters is the pullback. -/
theorem StablePBordTuple.toFamily_spatial (f : Fin (l' + 1) → Fin (l + 1))
    (p : StablePBordTuple n d m k l) :
    (p.spatial f).toFamily = p.toFamily.pull ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ :=
  rfl

/-- The inclusion of the topological simplex, as a continuous map. -/
noncomputable def stdIncl (l : ℕ) : C(TopologicalSimplex l, ExtSimplex l) :=
  ⟨stdToExt, continuous_stdToExt⟩

namespace ParamFamily

/-- A tuple of families over an extended simplex is smooth when it comes from a tuple of
disjoint bordisms. -/
def IsSmooth (F : ParamFamily n d m k (ExtSimplex l)) : Prop :=
  ∃ p : StablePBordTuple n d m k l, p.toFamily = F

/-- A tuple of families with smooth intervals whose members are submanifolds of
`ℝ^r × ℝ^d × |Δ^l|_e` submersed onto the extended simplex is smooth. -/
theorem isSmooth_of_submersion (F : ParamFamily n d m k (ExtSimplex l))
    (hlo : ∀ i j, ExtSimplex.IsSmooth (F.grid.lo i j))
    (hhi : ∀ i j, ExtSimplex.IsSmooth (F.grid.hi i j))
    (h : ∀ β, ∀ p ∈ F.part β, ∀ j, r ≤ j → p.1.1 j = 0)
    (hsub : ∀ β, ∀ x ∈ {x : Total r d l | ((extendZero r x.1, x.2.1), x.2.2) ∈ F.part β},
      IsSubmersiveOnAt (n + l)
        (Total.toAmbient '' {x : Total r d l | ((extendZero r x.1, x.2.1), x.2.2) ∈ F.part β})
        (simplexProj r d l) (simplexDirection l) x.toAmbient) :
    F.IsSmooth := by
  let I : ∀ i : Fin d, IntSimplex (k i) l := fun i ↦
    { a := fun j ↦ F.grid.lo i j
      b := fun j ↦ F.grid.hi i j
      smooth_a := hlo i
      smooth_b := hhi i
      lt := F.grid.lo_lt_hi i
      a_mono := fun _ _ hij s ↦ F.grid.monotone_lo i s hij
      b_mono := fun _ _ hij s ↦ F.grid.monotone_hi i s hij }
  let M : Fin m → Set (Total r d l) := fun β ↦
    {x | ((extendZero r x.1, x.2.1), x.2.2) ∈ F.part β}
  have hbundle : ∀ β, paramBundle (Total.toInf '' M β) = F.part β := fun β ↦ by
    ext p
    constructor
    · rintro ⟨x, hx, hxp⟩
      rw [Prod.ext_iff] at hxp
      obtain ⟨h1, h2⟩ := hxp
      have : (((extendZero r x.1, x.2.1), x.2.2) : Canon.Bordism.Ambient d × ExtSimplex l) = p :=
        Prod.ext (Prod.ext h1 (congrArg Prod.fst h2 : x.2.1 = p.1.2))
          (congrArg Prod.snd h2 : x.2.2 = p.2)
      exact this ▸ hx
    · intro hp
      obtain ⟨q, rfl⟩ := exists_paramIncl (h β p hp)
      exact ⟨(q.1.1, q.1.2, q.2), hp, rfl⟩
  obtain ⟨R, hR⟩ := F.exists_forall_isParamFamilyIn
  have hcont : Continuous fun x : Total r d l ↦
      (((extendZero r x.1, x.2.1), x.2.2) : Canon.Bordism.Ambient d × ExtSimplex l) :=
    (continuous_paramIncl r).comp ((continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
  have hσ : ∀ β, ∃ σ : PBordSimplex r n d k l, σ.I = I ∧ σ.M = M β := fun β ↦ by
    refine ⟨⟨I, M β, fun x hx ↦ (hR β).mem_box _ hx, ?_, ?_, ?_, hsub β, ?_⟩, rfl, rfl⟩
    · refine (Bornology.forall_isBounded_image_eval_iff).1 fun i ↦ ?_
      refine (Bornology.forall_isBounded_image_eval_iff.2 (hR β).bounded (i : ℕ)).subset ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hx, rfl⟩, dif_pos i.2⟩
    · exact fun x hx hbox ↦
        (hR β).isClosed _ (map_mem_closure (f := fun x : Total r d l ↦
          (((extendZero r x.1, x.2.1), x.2.2) : Canon.Bordism.Ambient d × ExtSimplex l))
          hcont hx fun _ h ↦ h) hbox
    · intro K hKB hK
      have hL := (hR β).proper hK hKB
      have heq : M β ∩ Prod.snd ⁻¹' K =
          (fun p : Canon.Bordism.Ambient d × ExtSimplex l ↦
            ((fun i : Fin r ↦ p.1.1 i, p.1.2, p.2) : Total r d l)) ''
              (F.part β ∩ paramTime ⁻¹' K) := by
        ext x
        constructor
        · exact fun hx ↦ ⟨((extendZero r x.1, x.2.1), x.2.2), hx,
            Prod.ext (funext fun i ↦ dif_pos i.2) rfl⟩
        · rintro ⟨p, ⟨hp, hpK⟩, rfl⟩
          obtain ⟨q, rfl⟩ := exists_paramIncl (h β p hp)
          have hq : ((fun i : Fin r ↦ (paramIncl r q).1.1 i, (paramIncl r q).1.2,
              (paramIncl r q).2) : Total r d l) = (q.1.1, q.1.2, q.2) :=
            Prod.ext (funext fun i ↦ dif_pos i.2) rfl
          show ((fun i : Fin r ↦ (paramIncl r q).1.1 i, (paramIncl r q).1.2,
            (paramIncl r q).2) : Total r d l) ∈ _
          rw [hq]
          exact ⟨hp, hpK⟩
      rw [heq]
      exact hL.image continuous_toTotal
    · intro i j x hx hxa hxb
      obtain ⟨hxM, c, G, hc, hG, -, hGsub⟩ := hsub β x hx
      refine ⟨hxM, c, G, hc, hG, fun e he => hG.cutProj_mem hx i he, ?_⟩
      rintro ⟨wt, ws⟩ ⟨-, hws⟩
      obtain ⟨e₁, he₁, he₁s⟩ := hGsub ws hws
      have hvert := (hR β).submersive _ hx i j ⟨hxa, hxb⟩
        (fun j ↦ (if hj : i ≤ j then wt ⟨j, hj⟩ else 0) - e₁.2.1 j)
      obtain ⟨e₂, he₂, he₂t⟩ := hvert
      have hq : (((extendZero r x.1, x.2.1), x.2.2) : Canon.Bordism.Ambient d × ExtSimplex l) =
          paramIncl r ((x.1, x.2.1), x.2.2) := rfl
      rw [hq, paramTangent_paramIncl (h β)] at he₂
      obtain ⟨v, hv, rfl⟩ := he₂
      have hset : {u | (u, x.2.2) ∈ paramIncl r ⁻¹' F.part β} =
          {u | (u, x.2.2) ∈ bundleSet (M β)} := rfl
      have hv' : v ∈ verticalSpace (M β) x := by
        rw [hset] at hv
        exact (span_tangentConeAt_eq_verticalSpace hx (hsub β x hx)).le hv
      have hv0 : fderiv ℝ G x.toAmbient (v.1, v.2, 0) = 0 := by
        have := Submodule.mem_comap.1 hv'
        rw [tangentSpace_eq_ker hG ⟨x, hx, rfl⟩] at this
        exact this
      refine ⟨e₁ + ((v.1, v.2, 0) : Ambient r d l), by rw [map_add, he₁, hv0, add_zero],
        Prod.ext (funext fun j' ↦ ?_) ?_⟩
      swap
      · change (e₁ + ((v.1, v.2, 0) : Ambient r d l)).2.2 = ws
        simpa [simplexProj] using he₁s
      have hj' : v.2 j'.1 = (if hj : i ≤ j'.1 then wt ⟨j'.1, hj⟩ else 0) - e₁.2.1 j'.1 :=
        he₂t j'.1 j'.2
      show e₁.2.1 j'.1 + v.2 j'.1 = wt j'
      rw [hj', dif_pos j'.2]
      ring
  choose σ hσI hσM using hσ
  refine ⟨⟨(I, fun β ↦ Total.toInf '' M β), ⟨r, fun β ↦ ⟨σ β, hσI β, by rw [hσM]⟩⟩,
    fun β β' hne ↦ ?_⟩, ParamFamily.ext rfl (funext hbundle)⟩
  rw [Function.onFun, ← disjoint_image_iff (f := fun x : TotalInf d l ↦ ((x.1, x.2.1), x.2.2))]
  · have himg : ∀ β, (fun x : TotalInf d l ↦ ((x.1, x.2.1), x.2.2)) '' (Total.toInf '' M β) =
        F.part β := fun β ↦ by
      rw [← hbundle β]
      ext p
      exact ⟨fun ⟨x, hx, hp⟩ ↦ hp ▸ hx, fun hp ↦ ⟨(p.1.1, p.1.2, p.2), hp, rfl⟩⟩
    rw [himg, himg]
    exact F.disjoint hne
  · exact fun x y h ↦ by simp only [Prod.ext_iff] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

end ParamFamily

end HigherBord
