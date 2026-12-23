/-
Values of Morse functions along diffeomorphisms of bordisms.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.PartCut
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabExists
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Value

/-!
# Values along diffeomorphisms

Values of Morse functions with distinct critical values exist and are carried along diffeomorphisms
of bordisms which cover diffeomorphisms of the ends: the two values differ by the values of these.

## Main results

* `BordismPresentation.IsMorseFunctionOn.exists_isCut`: cuts at regular levels.
* `BordismPresentation.Surgery.Rules.el_natural`: naturality for the pieces of two functions
  whose circles correspond.
* `BordismPresentation.Surgery.Rules.exists_hasValue`: values exist.
* `BordismPresentation.Surgery.Rules.HasValue.exists_transport`: transport along diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N A B M' N' : ClosedOrientedManifold m}

namespace IsPart

variable {W : BordismB M N} {f : W.carrier → ℝ} {c d : ℝ} {V : BordismB A B}
  {j : V.carrier → W.carrier}

/-- A part relabelled at its incoming end is a part. -/
theorem relabelIn {A' : ClosedOrientedManifold m} (h : IsPart W f c d V j)
    (g : A'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ A.carrier) (hg : A'.orientation.Preserves A.orientation g) :
    IsPart W f c d (V.relabelIn g hg) j :=
  { h with
    inCollar := h.inCollar.imp fun _ hε => ⟨hε.1, fun p hp => hε.2 (p.1, g p.2) hp⟩ }

/-- A part relabelled at its outgoing end is a part. -/
theorem relabelOut {B' : ClosedOrientedManifold m} (h : IsPart W f c d V j)
    (g : B.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ B'.carrier) (hg : B.orientation.Preserves B'.orientation g) :
    IsPart W f c d (V.relabelOut g hg) j :=
  { h with
    outCollar := h.outCollar.imp fun _ hε => ⟨hε.1, fun p hp => hε.2 (p.1, g.symm p.2) hp⟩ }

end IsPart

namespace Surgery

section Index

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- A map which is continuous and differentiable at the point carries the two dimensions of the
function pulled back to those of the function. -/
theorem HasIndexAt.comp {F : Y → ℝ} {g : X → Y} {p : X} {k l : ℕ}
    (h : HasIndexAt I (F ∘ g) p k l) (hg : MDifferentiableAt I J g p) (hc : Continuous g) :
    HasIndexAt J F (g p) k l :=
  ⟨h.1.imp' (g ∘ ·) fun _ hδ => hδ.comp hg (Eventually.of_forall fun _ => hc.continuousAt),
    h.2.imp' (g ∘ ·) fun _ hδ => IsUpDisc.comp (F := fun y => -F y) hδ hg
      (Eventually.of_forall fun _ => hc.continuousAt)⟩

end Index

variable {L K M L' M' : ClosedOrientedManifold 2}

/-- A regular level between the ends cuts a Morse function. -/
theorem _root_.BordismPresentation.IsMorseFunctionOn.exists_isCut {W : BordismB L M}
    {f : W.carrier → ℝ} {a b c : ℝ} (h : IsMorseFunctionOn W f a b) (hac : a < c) (hcb : c < b)
    (hreg : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x) :
    ∃ (K : ClosedOrientedManifold 2) (W₁ : BordismB L K) (W₂ : BordismB K M)
      (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier),
      IsCut W f a c b W₁ W₂ j₁ j₂ := by
  obtain ⟨K, W₁, W₂, j₁, j₂, -, h₁, h₂, hi, ho, hs, hmk⟩ := h.exists_cut hac hcb hreg
  exact ⟨K, W₁, W₂, j₁, j₂, h₁, h₂, hi, ho, hs, hmk⟩

namespace IsCut

variable {W : BordismB L M} {f : W.carrier → ℝ} {a b c : ℝ} {W₁ : BordismB L K}
  {W₂ : BordismB K M} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- No critical point lies on the level of a cut. -/
theorem apply_ne (hcut : IsCut W f a c b W₁ W₂ j₁ j₂) (h : IsMorseFunctionOn W f a b)
    {x : W.carrier} (hx : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x) : f x ≠ c := by
  intro hxc
  obtain ⟨w, rfl⟩ : x ∈ range j₁ := by
    rw [hcut.isPart_left.range_eq]
    exact ⟨hcut.isPart_left.lt.le.trans hxc.ge, hxc.le⟩
  obtain ⟨hm, hC⟩ := hcut.isPart_left.isMorseFunctionOn h
  have hw : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) w := hC.ge hx
  exact (hm.apply_mem_Ioo_of_isCriticalPoint hw).2.ne hxc

/-- The critical points of the whole are those of the two parts. -/
theorem criticalPoints_eq (hcut : IsCut W f a c b W₁ W₂ j₁ j₂) (h : IsMorseFunctionOn W f a b) :
    {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} =
      j₁ '' {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x} ∪
        j₂ '' {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₂) x} := by
  rw [hcut.isPart_left.image_criticalPoints h, hcut.isPart_right.image_criticalPoints h]
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => hx.elim (·.1) (·.1)⟩
  obtain ⟨h1, h2⟩ := h.apply_mem_Ioo_of_isCriticalPoint hx
  exact (le_total (f x) c).imp (fun hle => ⟨hx, h1.le, hle⟩) fun hle => ⟨hx, hle, h2.le⟩

/-- The numbers of critical points of the two parts add up. -/
theorem ncard_eq (hcut : IsCut W f a c b W₁ W₂ j₁ j₂) (h : IsMorseFunctionOn W f a b) :
    {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}.ncard =
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.ncard +
        {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₂) x}.ncard := by
  rw [hcut.criticalPoints_eq h, ncard_union_eq ?_
    ((hcut.isPart_left.isMorseFunctionOn h).1.finite_criticalPoints.image _)
    ((hcut.isPart_right.isMorseFunctionOn h).1.finite_criticalPoints.image _),
    ncard_image_of_injective _ hcut.isPart_left.injective,
    ncard_image_of_injective _ hcut.isPart_right.injective]
  rw [hcut.isPart_left.image_criticalPoints h, hcut.isPart_right.image_criticalPoints h,
    disjoint_left]
  rintro x ⟨hx, -, h1⟩ ⟨-, h2, -⟩
  exact hcut.apply_ne h hx (le_antisymm h1 h2)

end IsCut

namespace Rules

universe v u

variable {D : Type u} [Category.{v} D] {R : Rules D}

/-- Moving an inverse and a map across a composite. -/
theorem comp_comp_eq_of_eq {C : Type*} [Category C] {a a' k m m' : C} {i : a' ⟶ a} {j : a ⟶ a'}
    {x₁ : a ⟶ k} {x₂ : k ⟶ m} {y : m ⟶ m'} {w : a ⟶ m} {w' : a' ⟶ m'} (hw : x₁ ≫ x₂ = w)
    (hw' : w ≫ y = j ≫ w') (hij : i ≫ j = 𝟙 a') : (i ≫ x₁) ≫ x₂ ≫ y = w' := by
  rw [Category.assoc, ← Category.assoc x₁, hw, hw', ← Category.assoc, hij, Category.id_comp]

/-- The value of a class of diffeomorphisms depends only on the class. -/
theorem map_congr (R : Rules D) {x y : L ⟶ M} (hxy : x = y) (hx : Generation.diffeoClasses 2 x)
    (hy : Generation.diffeoClasses 2 y) : R.map x hx = R.map y hy := by
  subst hxy
  rfl

/-- The values of a diffeomorphism and of its inverse compose to the identity. -/
theorem map_symm_comp_map (R : Rules D) (g : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hg : L.orientation.Preserves M.orientation g) :
    R.map _ (Generation.diffeoClasses.ofDiffeo g.symm (preserves_symm g hg)) ≫
      R.map _ (Generation.diffeoClasses.ofDiffeo g hg) = 𝟙 (R.obj M) := by
  rw [← R.map_comp, ← R.map_id M]
  refine R.map_congr ?_ _ _
  refine (Hom.ofDiffeo_comp_ofDiffeo g.symm _ g hg).trans (Eq.trans ?_ (Hom.ofDiffeo_refl M))
  congr 1
  exact g.symm_trans_self

/-- The values of a diffeomorphism and of its inverse compose to the identity. -/
theorem map_comp_map_symm (R : Rules D) (g : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hg : L.orientation.Preserves M.orientation g) :
    R.map _ (Generation.diffeoClasses.ofDiffeo g hg) ≫
      R.map _ (Generation.diffeoClasses.ofDiffeo g.symm (preserves_symm g hg)) = 𝟙 (R.obj L) := by
  rw [← R.map_comp, ← R.map_id L]
  refine R.map_congr ?_ _ _
  refine (Hom.ofDiffeo_comp_ofDiffeo g hg g.symm _).trans (Eq.trans ?_ (Hom.ofDiffeo_refl L))
  congr 1
  exact g.self_trans_symm

/-- **Naturality for the pieces of two functions.**  Diffeomorphisms `g₁`, `g₂` of the ends which
carry the class of the first piece to that of the second and its circles to upper circles at the
critical point of the second function intertwine the values. -/
theorem el_natural (R : Rules D) {W : BordismB L M} {W' : BordismB L' M'} {f : W'.carrier → ℝ}
    {p : W'.carrier} {a b : ℝ} (h : IsMorseFunctionOn W' f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p})
    {Q : Piece (Hom.mk W : L ⟶ M)} {P : Piece (Hom.mk W' : L' ⟶ M')}
    (hP : IsSlabPiece W' f p P)
    (g₁ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hg₁ : L.orientation.Preserves L'.orientation g₁)
    (g₂ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg₂ : M.orientation.Preserves M'.orientation g₂)
    (hmk : (Hom.mk W).comp (Hom.ofDiffeo g₂ hg₂) = (Hom.ofDiffeo g₁ hg₁).comp (Hom.mk W'))
    (hQ : HasIndexAt (𝓡∂ (2 + 1)) f p Q.index (3 - Q.index))
    (hin : ∀ γ ∈ Q.inCircle, IsUpperCircle (𝓡∂ (2 + 1)) (fun x => -f x) p
      (W'.inEnd.comp ((g₁.toHomeomorph : C(L.carrier, L'.carrier)).comp γ)))
    (hout : ∀ γ ∈ Q.outCircle, IsUpperCircle (𝓡∂ (2 + 1)) f p
      (W'.outEnd.comp ((g₂.toHomeomorph : C(M.carrier, M'.carrier)).comp γ))) :
    R.el Q ≫ R.map _ (Generation.diffeoClasses.ofDiffeo g₂ hg₂) =
      R.map _ (Generation.diffeoClasses.ofDiffeo g₁ hg₁) ≫ R.el P := by
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p := hC.ge (mem_singleton p)
  have hPi := P.index_le_three
  have hQi := Q.index_le_three
  have hidx : Q.index = P.index := (hQ.unique h.contMDiff (h.isInteriorPoint hp) hp
    hP.hasIndexAt (by rw [finrank_euclideanSpace_fin]; omega)
    (by rw [finrank_euclideanSpace_fin]; omega)).1
  refine R.natural g₁ hg₁ g₂ hg₂ Q P hmk hidx ?_ ?_ <;>
    rcases Q with _ | ⟨γ, hb⟩ | ⟨γ, hb⟩ | _ <;>
    rcases P with _ | ⟨γ', hb'⟩ | ⟨γ', hb'⟩ | _ <;> simp [Piece.index] at hidx <;>
    simp only [Piece.inCircle, Piece.outCircle, Option.map] <;>
    first | exact Option.Rel.none | skip
  · refine Option.Rel.some (sameCircle_of_isUpperCircle (W := W'.reverse) h.reverse
      (criticalPoints_reverse hC (a + b)) (hP.hasIndexAt.const_sub (a + b)) ?_ ?_)
    · have h1 := (hin γ rfl).add_const (a + b)
      rwa [show (fun x => -f x + (a + b)) = fun x => a + b - f x from funext fun x => by ring]
        at h1
    · have h1 := (hP.inCircle γ' rfl).add_const (a + b)
      rwa [show (fun x => -f x + (a + b)) = fun x => a + b - f x from funext fun x => by ring]
        at h1
  · exact Option.Rel.some (sameCircle_of_isUpperCircle h hC hP.hasIndexAt (hout γ rfl)
      (hP.outCircle γ' rfl))

variable {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ} {v : R.obj L ⟶ R.obj M}

/-- A function with a value is a Morse function. -/
theorem HasValue.isMorseFunctionOn (hv : R.HasValue W f a b v) : IsMorseFunctionOn W f a b := by
  cases hv with
  | regular h => exact h
  | single h => exact h
  | cut h => exact h

/-- A function with a value has distinct critical values. -/
theorem HasValue.injOn (hv : R.HasValue W f a b v) :
    InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} := by
  induction hv with
  | regular h hC => exact hC ▸ injOn_empty _
  | single h hC => exact hC ▸ injOn_singleton _ _
  | @cut L K M W f a c b h W₁ W₂ j₁ j₂ hcut hne₁ hne₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
    rw [hcut.criticalPoints_eq h]
    have hlt : ∀ {w}, w ∈ {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x} →
        f (j₁ w) < c := fun hw =>
      ((hcut.isPart_left.isMorseFunctionOn h).1.apply_mem_Ioo_of_isCriticalPoint hw).2
    have hgt : ∀ {w}, w ∈ {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₂) x} →
        c < f (j₂ w) := fun hw =>
      ((hcut.isPart_right.isMorseFunctionOn h).1.apply_mem_Ioo_of_isCriticalPoint hw).1
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) _ (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩) e
    · exact congrArg j₁ (ih₁ hw hw' e)
    · exact absurd e ((hlt hw).trans (hgt hw')).ne
    · exact absurd e ((hlt hw').trans (hgt hw)).ne'
    · exact congrArg j₂ (ih₂ hw hw' e)

/-- **Values exist** when the critical values are distinct. -/
theorem exists_hasValue (R : Rules D) (h : IsMorseFunctionOn W f a b)
    (hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}) :
    ∃ v, R.HasValue W f a b v := by
  induction hn : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}.ncard using Nat.strong_induction_on
    generalizing L M a b with
  | _ n ih =>
    subst hn
    have hfin := h.finite_criticalPoints
    rcases eq_empty_or_nonempty {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} with he | hne
    · exact ⟨_, .regular h he (h.diffeoClasses_mk (eq_empty_iff_forall_notMem.1 he))⟩
    obtain ⟨p, hp, hmin⟩ := hfin.exists_minimalFor f _ hne
    by_cases hone : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p}
    · obtain ⟨P, hP⟩ := exists_isSlabPiece h hone
      exact ⟨_, .single h hone hP⟩
    obtain ⟨q, hq, hmin'⟩ := (hfin.sdiff (t := {p})).exists_minimalFor f _
      (by
        by_contra hem
        refine hone (Set.ext fun x => ⟨fun hx => ?_, fun hx => hx ▸ hp⟩)
        by_contra hxp
        exact hem ⟨x, hx, hxp⟩)
    have hpq : f p < f q := by
      rcases lt_or_ge (f p) (f q) with hlt | hge
      · exact hlt
      · exact absurd (hinj hq.1 hp (le_antisymm hge (hmin hq.1 hge))) hq.2
    obtain ⟨c, hc₁, hc₂⟩ := exists_between hpq
    have hreg : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x := fun x hx hcx => by
      rcases eq_or_ne x p with rfl | hxp
      · exact hc₁.ne hx
      · have := hmin' ⟨hcx, hxp⟩ (hx.le.trans hc₂.le)
        linarith
    obtain ⟨hap, -⟩ := h.apply_mem_Ioo_of_isCriticalPoint hp
    obtain ⟨-, hqb⟩ := h.apply_mem_Ioo_of_isCriticalPoint hq.1
    obtain ⟨K, W₁, W₂, j₁, j₂, hcut⟩ := h.exists_isCut (hap.trans hc₁) (hc₂.trans hqb) hreg
    obtain ⟨hm₁, hC₁⟩ := hcut.isPart_left.isMorseFunctionOn h
    obtain ⟨hm₂, hC₂⟩ := hcut.isPart_right.isMorseFunctionOn h
    have hne₁ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.Nonempty := by
      obtain ⟨w, rfl⟩ : p ∈ range j₁ := hcut.isPart_left.range_eq.ge ⟨hap.le, hc₁.le⟩
      exact ⟨w, hC₁.ge hp⟩
    have hne₂ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₂) x}.Nonempty := by
      obtain ⟨w, rfl⟩ : q ∈ range j₂ := hcut.isPart_right.range_eq.ge ⟨hc₂.le, hqb.le⟩
      exact ⟨w, hC₂.ge hq.1⟩
    have hn := hcut.ncard_eq h
    have hn₁ := hne₁.ncard_pos hm₁.finite_criticalPoints
    have hn₂ := hne₂.ncard_pos hm₂.finite_criticalPoints
    obtain ⟨v₁, hv₁⟩ := ih _ (by omega) hm₁ (fun x hx y hy e =>
      hcut.isPart_left.injective (hinj (hC₁.le hx) (hC₁.le hy) e)) rfl
    obtain ⟨v₂, hv₂⟩ := ih _ (by omega) hm₂ (fun x hx y hy e =>
      hcut.isPart_right.injective (hinj (hC₂.le hx) (hC₂.le hy) e)) rfl
    exact ⟨_, .cut h hcut hne₁ hne₂ hv₁ hv₂⟩

/-- **Transport.**  A diffeomorphism of bordisms over diffeomorphisms of the ends carries values
to values, changed by the values of these. -/
theorem HasValue.exists_transport (hv : R.HasValue W f a b v) {W' : BordismB L' M'}
    {f' : W'.carrier → ℝ} (h' : IsMorseFunctionOn W' f' a b)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ) (hf : ∀ x, f' (ψ x) = f x)
    (gA : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hA : L.orientation.Preserves L'.orientation gA)
    (gB : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hB : M.orientation.Preserves M'.orientation gB)
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd (gA x))
    (hout : ∀ y, ψ (W.outEnd y) = W'.outEnd (gB y)) :
    ∃ v', R.HasValue W' f' a b v' ∧ v ≫ R.map _ (Generation.diffeoClasses.ofDiffeo gB hB) =
      R.map _ (Generation.diffeoClasses.ofDiffeo gA hA) ≫ v' := by
  have hmk : ∀ {L M L' M' : ClosedOrientedManifold 2} {W : BordismB L M} {W' : BordismB L' M'}
      (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
      (_ : W.orientation.Preserves W'.orientation ψ)
      (gA : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hA : L.orientation.Preserves L'.orientation gA)
      (gB : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hB : M.orientation.Preserves M'.orientation gB),
      (∀ x, ψ (W.inEnd x) = W'.inEnd (gA x)) → (∀ y, ψ (W.outEnd y) = W'.outEnd (gB y)) →
      (Hom.mk W).comp (Hom.ofDiffeo gB hB) = (Hom.ofDiffeo gA hA).comp (Hom.mk W') := by
    intro L M L' M' W W' ψ hψ gA hA gB hB hin hout
    refine Hom.mk_comp_ofDiffeo_eq (equiv_of_boundary ψ hψ hin fun y => ?_)
    show ψ (W.outEnd (gB.symm y)) = W'.outEnd y
    rw [hout, gB.apply_symm_apply]
  induction hv generalizing L' M' with
  | @regular L M W f a b h hC hx =>
    have hp : IsPart W' f' a b W (ψ ∘ id) := h.isPart_id.diffeomorph_comp ψ hψ hf
    have hfun : f' ∘ (ψ ∘ id) = f := funext hf
    have hC' : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f' x} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      have h2 := (hp.isMorseFunctionOn h').2
      rw [hfun, hC] at h2
      exact (h2.ge (show ψ.symm x ∈ (ψ ∘ id) ⁻¹' _ from by
        show Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f' (ψ (ψ.symm x))
        rwa [ψ.apply_symm_apply])).elim
    refine ⟨_, .regular h' hC' (h'.diffeoClasses_mk (eq_empty_iff_forall_notMem.1 hC')), ?_⟩
    rw [← R.map_comp, ← R.map_comp]
    exact R.map_congr (hmk ψ hψ gA hA gB hB hin hout) _ _
  | @single L M W f a b h p hC P hP =>
    have hp : IsPart W' f' a b W (ψ ∘ id) := h.isPart_id.diffeomorph_comp ψ hψ hf
    have hfun : f' ∘ (ψ ∘ id) = f := funext hf
    have hfψ : f' ∘ ψ = f := funext hf
    have hC' : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f' x} = {ψ p} := by
      have h2 := (hp.isMorseFunctionOn h').2
      rw [hfun, hC] at h2
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · have h3 : ψ.symm x ∈ ({p} : Set W.carrier) := h2.ge (by
          show Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f' (ψ (ψ.symm x))
          rwa [ψ.apply_symm_apply])
        rw [mem_singleton_iff] at h3 ⊢
        rw [← h3, ψ.apply_symm_apply]
      · rintro rfl
        exact h2.le (mem_singleton p)
    obtain ⟨P', hP'⟩ := exists_isSlabPiece h' hC'
    refine ⟨_, .single h' hC' hP', R.el_natural h' hC' hP' gA hA gB hB
      (hmk ψ hψ gA hA gB hB hin hout) ?_ ?_ ?_⟩
    · exact (HasIndexAt.comp (F := f') (hfψ ▸ hP.hasIndexAt)
        (ψ.mdifferentiable (by simp) p) ψ.continuous)
    · intro γ hγ
      have h1 := IsUpperCircle.comp (F := fun y => -f' y)
        ⟨ψ, ψ.continuous⟩ (σ := W.inEnd.comp γ) (p := p)
        (by simpa [Function.comp_def, hf] using hP.inCircle γ hγ) (ψ.mdifferentiable (by simp) p)
      rwa [show (⟨ψ, ψ.continuous⟩ : C(W.carrier, W'.carrier)).comp (W.inEnd.comp γ) =
        W'.inEnd.comp ((gA.toHomeomorph : C(_, _)).comp γ) from
        ContinuousMap.ext fun u => hin (γ u)] at h1
    · intro γ hγ
      have h1 := IsUpperCircle.comp (F := f')
        ⟨ψ, ψ.continuous⟩ (σ := W.outEnd.comp γ) (p := p)
        (by simpa [Function.comp_def, hf] using hP.outCircle γ hγ) (ψ.mdifferentiable (by simp) p)
      rwa [show (⟨ψ, ψ.continuous⟩ : C(W.carrier, W'.carrier)).comp (W.outEnd.comp γ) =
        W'.outEnd.comp ((gB.toHomeomorph : C(_, _)).comp γ) from
        ContinuousMap.ext fun u => hout (γ u)] at h1
  | @cut L K M W f a c b h W₁ W₂ j₁ j₂ hcut hne₁ hne₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
    let W₁' := W₁.relabelIn gA.symm (preserves_symm gA hA)
    let W₂' := W₂.relabelOut gB hB
    have hp₁ : IsPart W' f' a c W₁' (ψ ∘ j₁) :=
      (hcut.isPart_left.diffeomorph_comp ψ hψ hf).relabelIn _ _
    have hp₂ : IsPart W' f' c b W₂' (ψ ∘ j₂) :=
      (hcut.isPart_right.diffeomorph_comp ψ hψ hf).relabelOut _ _
    have hg₁ : f' ∘ (ψ ∘ j₁) = f ∘ j₁ := funext fun w => hf (j₁ w)
    have hg₂ : f' ∘ (ψ ∘ j₂) = f ∘ j₂ := funext fun w => hf (j₂ w)
    have hm₁ : IsMorseFunctionOn W₁' (f ∘ j₁) a c := hg₁ ▸ (hp₁.isMorseFunctionOn h').1
    have hm₂ : IsMorseFunctionOn W₂' (f ∘ j₂) c b := hg₂ ▸ (hp₂.isMorseFunctionOn h').1
    obtain ⟨v₁', hv₁', e₁⟩ := ih₁ (W' := W₁') hm₁ (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) (fun _ => rfl) gA hA
      (Diffeomorph.refl _ _ _) (preserves_refl K)
      (fun x => by
        show W₁.inEnd x = W₁.inEnd (gA.symm (gA x))
        rw [gA.symm_apply_apply])
      (fun _ => rfl)
    obtain ⟨v₂', hv₂', e₂⟩ := ih₂ (W' := W₂') hm₂ (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) (fun _ => rfl)
      (Diffeomorph.refl _ _ _) (preserves_refl K) gB hB (fun _ => rfl)
      (fun y => by
        show W₂.outEnd y = W₂.outEnd (gB.symm (gB y))
        rw [gB.symm_apply_apply])
    have hmk' : (Hom.mk W₁').comp (Hom.mk W₂') = Hom.mk W' := by
      show ((Hom.mk (W₁.relabelIn gA.symm _) : L' ⟶ K) ≫ Hom.mk (W₂.relabelOut gB hB) : L' ⟶ M') =
        Hom.mk W'
      rw [← Hom.ofDiffeo_comp_mk, ← Hom.mk_comp_ofDiffeo]
      show (((Hom.ofDiffeo gA.symm (preserves_symm gA hA) : L' ⟶ L) ≫ Hom.mk W₁ : L' ⟶ K) ≫
        ((Hom.mk W₂ : K ⟶ M) ≫ Hom.ofDiffeo gB hB : K ⟶ M') : L' ⟶ M') = Hom.mk W'
      have e : ((Hom.mk W₁ : L ⟶ K) ≫ (Hom.mk W₂ : K ⟶ M) : L ⟶ M) = Hom.mk W := hcut.mk_comp_mk
      have e' : ((Hom.mk W : L ⟶ M) ≫ (Hom.ofDiffeo gB hB : M ⟶ M') : L ⟶ M') =
        (Hom.ofDiffeo gA hA : L ⟶ L') ≫ (Hom.mk W' : L' ⟶ M') := hmk ψ hψ gA hA gB hB hin hout
      have e'' : ((Hom.ofDiffeo gA.symm (preserves_symm gA hA) : L' ⟶ L) ≫
          (Hom.ofDiffeo gA hA : L ⟶ L') : L' ⟶ L') = 𝟙 L' := by
        refine (Hom.ofDiffeo_comp_ofDiffeo gA.symm _ gA hA).trans
          (Eq.trans ?_ (Hom.ofDiffeo_refl L'))
        congr 1
        exact gA.symm_trans_self
      exact comp_comp_eq_of_eq e e' e''
    have hv' : R.HasValue W' f' a b (v₁' ≫ v₂') := by
      refine .cut h' ⟨hp₁, hp₂, fun x' => ?_, fun y' => ?_,
        fun z => congrArg ψ (hcut.seam z), hmk'⟩ ?_ ?_ ?_ ?_
      · show ψ (j₁ (W₁.inEnd (gA.symm x'))) = W'.inEnd x'
        rw [hcut.apply_inEnd, hin, gA.apply_symm_apply]
      · show ψ (j₂ (W₂.outEnd (gB.symm y'))) = W'.outEnd y'
        rw [hcut.apply_outEnd, hout, gB.apply_symm_apply]
      · exact (congrArg (fun g : W₁'.carrier → ℝ =>
          {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x}.Nonempty) hg₁).mpr hne₁
      · exact (congrArg (fun g : W₂'.carrier → ℝ =>
          {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x}.Nonempty) hg₂).mpr hne₂
      · exact (congrArg (fun g : W₁'.carrier → ℝ => R.HasValue W₁' g a c v₁') hg₁).mpr hv₁'
      · exact (congrArg (fun g : W₂'.carrier → ℝ => R.HasValue W₂' g c b v₂') hg₂).mpr hv₂'
    refine ⟨_, hv', ?_⟩
    rw [R.map_ofDiffeo_refl] at e₁ e₂
    rw [Category.id_comp] at e₂
    rw [Category.comp_id] at e₁
    rw [Category.assoc, e₂, ← Category.assoc, e₁]

end Rules

end Surgery

end BordismPresentation
