/-
Comparisons of values on systems of discs are determined at a generating family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Transfer
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ConfigurationPaths

/-!
# Comparisons determined at one family of discs

Two comparisons which agree at a family agree at the smaller discs inside it, as splitting,
forgetting and renumbering determine the value there, and hence at every family joined to such
discs. On configurations inside `n` discs they are determined at the whole discs.

* `DiscSystem.Comparison.app_eq_pre`
* `DiscSystem.Comparison.app_eq_of_generates`
* `DiscSystem.Comparison.app_eq_conf`
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem.Comparison

universe uY uZ uA vA uE vE uF vF

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  [MonoidalCategory A] {E : Type uE} [Category.{vE} E] {E' : Type uF} [Category.{vF} E']
  {V : Value S A E} {V' : Value T A E'} {O : Ops V} {O' : Ops V'} {φ : Map S T} {Φ : E ⥤ E'}
  {κ κ' : Comparison O O' φ Φ} {r n : ℕ}

/-- Agreement is kept along paths of families. -/
theorem app_eq_of_joined {e e' : S.Y r} (hj : Joined e e')
    (h : (κ.app r).hom.app ⟨e⟩ = (κ'.app r).hom.app ⟨e⟩) :
    (κ.app r).hom.app ⟨e'⟩ = (κ'.app r).hom.app ⟨e'⟩ := by
  let q : FundamentalGroupoid.mk e ⟶ FundamentalGroupoid.mk e' :=
    Path.Homotopic.Quotient.mk hj.somePath
  refine (cancel_epi ((V r ⋙ (Functor.whiskeringRight _ _ _).obj Φ).map q)).1 ?_
  rw [(κ.app r).hom.naturality q, (κ'.app r).hom.naturality q, h]

/-- Agreement passes to the first disc split into two. -/
theorem app_eq_pair {e : S.Y (r + 1)}
    (h : (κ.app (r + 1)).hom.app ⟨e⟩ = (κ'.app (r + 1)).hom.app ⟨e⟩) :
    (κ.app (r + 2)).hom.app ⟨S.pre (DiscConfiguration.pair r) e⟩ =
      (κ'.app (r + 2)).hom.app ⟨S.pre (DiscConfiguration.pair r) e⟩ := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  have h' := κ.fuse_comm e X
  rw [h, κ'.fuse_comm e X] at h'
  exact ((Iso.cancel_iso_hom_right _ _ (V'.cast (φ.toMap_pre _ e) rfl ≪≫ O'.fuseAt _ X)).1 h').symm

/-- Agreement passes to the discs without the first. -/
theorem app_eq_drop {e : S.Y (r + 1)}
    (h : (κ.app (r + 1)).hom.app ⟨e⟩ = (κ'.app (r + 1)).hom.app ⟨e⟩) :
    (κ.app r).hom.app ⟨S.pre (DiscConfiguration.drop r) e⟩ =
      (κ'.app r).hom.app ⟨S.pre (DiscConfiguration.drop r) e⟩ := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  have h' := κ.unit_comm e X
  rw [h, κ'.unit_comm e X] at h'
  exact ((Iso.cancel_iso_hom_right _ _ (V'.cast (φ.toMap_pre _ e) rfl ≪≫ O'.unitAt _ X)).1 h').symm

/-- Agreement passes to renumbered discs. -/
theorem app_eq_relabel (τ : Equiv.Perm (Fin r)) {e : S.Y r}
    (h : (κ.app r).hom.app ⟨e⟩ = (κ'.app r).hom.app ⟨e⟩) :
    (κ.app r).hom.app ⟨S.pre (DiscConfiguration.relabel τ) e⟩ =
      (κ'.app r).hom.app ⟨S.pre (DiscConfiguration.relabel τ) e⟩ := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  obtain ⟨Y, rfl⟩ : ∃ Y : Fin r → A, X = Y ∘ τ :=
    ⟨X ∘ τ.symm, funext fun i ↦ (congrArg X (τ.symm_apply_apply i)).symm⟩
  have h' := κ.relabel_comm τ e Y
  rw [h, κ'.relabel_comm τ e Y] at h'
  exact ((Iso.cancel_iso_hom_right _ _ (V'.cast (φ.toMap_pre _ e) rfl ≪≫ O'.relabelAt τ _ Y)).1 h').symm

/-- Agreement at a family passes to all smaller discs inside it. -/
theorem app_eq_pre {y : S.Y n} (h : (κ.app n).hom.app ⟨y⟩ = (κ'.app n).hom.app ⟨y⟩)
    (c : DiscConfiguration r n) :
    (κ.app r).hom.app ⟨S.pre c y⟩ = (κ'.app r).hom.app ⟨S.pre c y⟩ := by
  refine configuration_induction (P := fun r c ↦
    (κ.app r).hom.app ⟨S.pre c y⟩ = (κ'.app r).hom.app ⟨S.pre c y⟩) ?_ ?_ ?_ ?_ ?_ c
  · rintro c rfl
    rw [show wholeDiscs id Function.injective_id = DiscConfiguration.relabel (1 : Equiv.Perm (Fin n))
      from rfl, S.pre_one]
    exact h
  · intro r c c' hj hc
    exact app_eq_of_joined ⟨hj.somePath.map ((orbitMap S y).toMap r).continuous⟩ hc
  · intro r c hc
    have := app_eq_pair hc
    rwa [S.pre_pre] at this
  · intro r c hc
    have := app_eq_drop hc
    rwa [S.pre_pre] at this
  · intro r τ c hc
    have := app_eq_relabel τ hc
    rwa [S.pre_pre] at this

/-- Comparisons which agree at a family generating the system are equal. -/
theorem app_eq_of_generates {y : S.Y n}
    (hgen : ∀ r (e : S.Y r), ∃ c : DiscConfiguration r n, Joined (S.pre c y) e)
    (h : (κ.app n).hom.app ⟨y⟩ = (κ'.app n).hom.app ⟨y⟩) : κ.app = κ'.app :=
  funext fun r ↦ Iso.ext (NatTrans.ext (funext fun e ↦
    let ⟨c, hc⟩ := hgen r e.as
    app_eq_of_joined hc (app_eq_pre h c)))

/-- On the configurations inside some discs comparisons are determined at the whole discs. -/
theorem app_eq_conf {V : Value (conf n) A E} {O : Ops V} {φ : Map (conf n) T}
    {κ κ' : Comparison O O' φ Φ}
    (h : (κ.app n).hom.app ⟨DiscConfiguration.relabel 1⟩ =
      (κ'.app n).hom.app ⟨DiscConfiguration.relabel 1⟩) : κ.app = κ'.app :=
  app_eq_of_generates (fun _ e ↦ ⟨e, by
    rw [show (conf n).pre e (DiscConfiguration.relabel 1) = e from compConfig_relabel_one e]
    exact Joined.refl e⟩) h

end FactorizationHomology.Bridge.DiscSystem.Comparison

end
